// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// Portions Copyright 2020-2026 Consensys Software Inc. (gnark-crypto).
// SPDX-License-Identifier: Apache-2.0 OR ISC
//
// Variable-time inversion modulo the order n of the NIST P-521 group, with
// Pornin's optimized binary GCD [P20], ported from gnark-crypto's
// Element.Inverse (binGCD* functions, Apache-2.0,
// https://github.com/consensys/gnark-crypto).
//
// Starting from (a, b) = (x, n), each round runs P521_BG_ROUND steps of the
// binary GCD (if a is odd: swap a and b when a < b, then a -= b; then halve a)
// on 64-bit approximations of a and b: their P521_BG_ROUND low bits and the
// high bits of the larger one [P20, Algorithm 2]. That gives the update
// factors of the round, which are then applied to the full-size a and b. Runs
// of zeros of a are skipped at once, rounds only process the words a and b
// still use, and the loop stops as soon as a = 0, leaving b = gcd(x, n) = 1.
//
// The factors u, v with a*k = u*x and b*k = v*x (mod n) are updated every two
// rounds and divided exactly by 2^(2*P521_BG_ROUND) after adding a multiple of
// n that clears their low bits, as in libsecp256k1's update_de_62: no
// correction factor is needed. Starting from u = k instead of 1 yields
// v = k * x^-1, so k = R mod n gives the Montgomery form directly.
//
// Unlike gnark-crypto, the swap in each binary GCD step is branchless: the
// comparison a < b is close to random, and compilers that emit a branch for it
// (GCC on x86-64) lose more to mispredictions than the algorithm saves.
//
// THE RUNNING TIME DEPENDS ON THE INPUT. Only use it on public values.
//
// [P20] T. Pornin, "Optimized Binary GCD for Modular Inversion",
//       https://eprint.iacr.org/2020/972

#ifndef OPENSSL_HEADER_EC_P521_SCALAR_INV_BINGCD_H
#define OPENSSL_HEADER_EC_P521_SCALAR_INV_BINGCD_H

#include <stdint.h>

#if defined(__SIZEOF_INT128__)
#define P521_SCALAR_INV_BINGCD_AVAILABLE

#define P521_BG_WORDS 9
// Binary GCD steps per round. The factors of a round satisfy |f| + |g| <= 2^s;
// the approximations keep s low bits and 64 - s >= s + 2 high bits. The
// factors of two rounds (|f| + |g| <= 2^60) keep the accumulators of
// p521_bg_apply_uv below 2^127.
#define P521_BG_ROUND 30
// Rounds that suffice for inputs below 2^521: ceil((2 * 521 - 1) / s) [P20].
#define P521_BG_MAX_ROUNDS ((2 * 521 - 1 + P521_BG_ROUND - 1) / P521_BG_ROUND)

static const uint64_t kP521BgOrder[P521_BG_WORDS] = {
    UINT64_C(0xbb6fb71e91386409), UINT64_C(0x3bb5c9b8899c47ae),
    UINT64_C(0x7fcc0148f709a5d0), UINT64_C(0x51868783bf2f966b),
    UINT64_C(0xfffffffffffffffa), UINT64_C(0xffffffffffffffff),
    UINT64_C(0xffffffffffffffff), UINT64_C(0xffffffffffffffff),
    UINT64_C(0x00000000000001ff)};
// -n^-1 mod 2^64.
static const uint64_t kP521BgOrderNegInv = UINT64_C(0x1d2f5ccd79a995c7);

static int p521_bg_is_zero(const uint64_t *x, int len) {
  uint64_t acc = 0;
  for (int i = 0; i < len; i++) {
    acc |= x[i];
  }
  return acc == 0;
}

// Sets *a_approx, *b_approx to the first len words of a and b if len = 1, and
// otherwise to their P521_BG_ROUND low bits below the high bits that start at
// the top bit of the larger one.
static void p521_bg_approx(const uint64_t a[P521_BG_WORDS],
                           const uint64_t b[P521_BG_WORDS], int len,
                           uint64_t *a_approx, uint64_t *b_approx) {
  if (len == 1) {
    *a_approx = a[0];
    *b_approx = b[0];
    return;
  }
  // The top word of a or b is not zero.
  const int l = 64 - __builtin_clzll(a[len - 1] | b[len - 1]);
  uint64_t ah = a[len - 1], bh = b[len - 1];
  if (l < 64) {
    ah = (ah << (64 - l)) | (a[len - 2] >> l);
    bh = (bh << (64 - l)) | (b[len - 2] >> l);
  }
  const uint64_t mask = (UINT64_C(1) << P521_BG_ROUND) - 1;
  *a_approx = (ah & ~mask) | (a[0] & mask);
  *b_approx = (bh & ~mask) | (b[0] & mask);
}

// Runs P521_BG_ROUND binary GCD steps on the approximations a and b (b odd)
// and returns the factors m = (f0, g0, f1, g1), scaled by 2^s: afterwards
// 2^s * (a, b) = (f0*a + g0*b, f1*a + g1*b). Halving a is done by doubling
// (f1, g1) instead, to keep integer factors. The factors are kept as uint64_t
// (two's complement) so that the shifts are well defined.
static void p521_bg_steps(uint64_t a, uint64_t b, int64_t m[4]) {
  uint64_t f0 = 1, g0 = 0, f1 = 0, g1 = 1;
  int i = P521_BG_ROUND;  // steps left
  while (i > 0) {
    if ((a & 1) == 0) {
      // The sentinel bit bounds the count by i, also for a = 0.
      const int k = __builtin_ctzll(a | (UINT64_C(1) << i));
      a >>= k;
      f1 <<= k;
      g1 <<= k;
      i -= k;
      continue;
    }
    {
      // Swap a, b (and their factors) when a < b, without a branch.
      const uint64_t sw = 0 - (uint64_t)(a < b);
      uint64_t t = (a ^ b) & sw;
      a ^= t;
      b ^= t;
      t = (f0 ^ f1) & sw;
      f0 ^= t;
      f1 ^= t;
      t = (g0 ^ g1) & sw;
      g0 ^= t;
      g1 ^= t;
    }
    a -= b;  // now even
    f0 -= f1;
    g0 -= g1;
  }
  m[0] = (int64_t)f0;
  m[1] = (int64_t)g0;
  m[2] = (int64_t)f1;
  m[3] = (int64_t)g1;
}

static void p521_bg_neg(uint64_t *x, int len) {
  uint64_t c = 1;
  for (int i = 0; i < len; i++) {
    const uint64_t t = ~x[i] + c;
    c = t < c;
    x[i] = t;
  }
}

// Sets (a, b) = (f0*a + g0*b, f1*a + g1*b) / 2^s on their first len words.
// The results, at most max(a, b) in absolute value, are made non-negative and
// *neg_a, *neg_b report which ones were negated. Returns the number of words
// they still use.
static int p521_bg_apply(uint64_t a[P521_BG_WORDS], uint64_t b[P521_BG_WORDS],
                         const int64_t m[4], int len, int *neg_a, int *neg_b) {
  const int s = P521_BG_ROUND;
  __int128 ca = 0, cb = 0;
  uint64_t pa = 0, pb = 0;  // previous low words
  for (int i = 0; i < len; i++) {
    const uint64_t ai = a[i], bi = b[i];
    ca += (__int128)m[0] * ai + (__int128)m[1] * bi;
    cb += (__int128)m[2] * ai + (__int128)m[3] * bi;
    const uint64_t la = (uint64_t)ca, lb = (uint64_t)cb;
    if (i > 0) {
      a[i - 1] = (pa >> s) | (la << (64 - s));
      b[i - 1] = (pb >> s) | (lb << (64 - s));
    }
    pa = la;
    pb = lb;
    ca >>= 64;
    cb >>= 64;
  }
  a[len - 1] = (pa >> s) | ((uint64_t)ca << (64 - s));
  b[len - 1] = (pb >> s) | ((uint64_t)cb << (64 - s));
  *neg_a = ca < 0;
  *neg_b = cb < 0;
  if (*neg_a) {
    p521_bg_neg(a, len);
  }
  if (*neg_b) {
    p521_bg_neg(b, len);
  }
  while (len > 1 && (a[len - 1] | b[len - 1]) == 0) {
    len--;
  }
  return len;
}

// Applies the factors m of two rounds (|f| + |g| <= 2^(2s)) to (u, v), held on
// ten words with a signed top word, and divides by 2^(2s) after adding the
// multiples mu*n and mv*n that clear the low 2s bits, chosen so that u and v
// stay in (-2n, n) (libsecp256k1's update_de_62).
static void p521_bg_apply_uv(uint64_t u[P521_BG_WORDS + 1],
                             uint64_t v[P521_BG_WORDS + 1],
                             const int64_t m[4]) {
  const int s = 2 * P521_BG_ROUND;
  const int64_t f0 = m[0], g0 = m[1], f1 = m[2], g1 = m[3];
  const int64_t su = (int64_t)u[P521_BG_WORDS] >> 63;
  const int64_t sv = (int64_t)v[P521_BG_WORDS] >> 63;
  int64_t mu = (f0 & su) + (g0 & sv);
  int64_t mv = (f1 & su) + (g1 & sv);
  const uint64_t cu = (uint64_t)f0 * u[0] + (uint64_t)g0 * v[0];
  const uint64_t cv = (uint64_t)f1 * u[0] + (uint64_t)g1 * v[0];
  // mu = -cu / n (mod 2^s), in (mu - 2^s, mu]; the subtraction inside the mask
  // is done modulo 2^64.
  const uint64_t mask = (UINT64_C(1) << s) - 1;
  mu -= (int64_t)(((uint64_t)mu - cu * kP521BgOrderNegInv) & mask);
  mv -= (int64_t)(((uint64_t)mv - cv * kP521BgOrderNegInv) & mask);

  __int128 au = 0, av = 0;
  uint64_t pu = 0, pv = 0;
  for (int i = 0; i < P521_BG_WORDS; i++) {
    const uint64_t ui = u[i], vi = v[i], ni = kP521BgOrder[i];
    au += (__int128)f0 * ui + (__int128)g0 * vi + (__int128)mu * ni;
    av += (__int128)f1 * ui + (__int128)g1 * vi + (__int128)mv * ni;
    const uint64_t lu = (uint64_t)au, lv = (uint64_t)av;
    if (i > 0) {
      u[i - 1] = (pu >> s) | (lu << (64 - s));
      v[i - 1] = (pv >> s) | (lv << (64 - s));
    }
    pu = lu;
    pv = lv;
    au >>= 64;
    av >>= 64;
  }
  // The top words are signed; n has none.
  const int64_t ut = (int64_t)u[P521_BG_WORDS], vt = (int64_t)v[P521_BG_WORDS];
  au += (__int128)f0 * ut + (__int128)g0 * vt;
  av += (__int128)f1 * ut + (__int128)g1 * vt;
  u[P521_BG_WORDS - 1] = (pu >> s) | ((uint64_t)au << (64 - s));
  v[P521_BG_WORDS - 1] = (pv >> s) | ((uint64_t)av << (64 - s));
  u[P521_BG_WORDS] = (uint64_t)(int64_t)(au >> s);
  v[P521_BG_WORDS] = (uint64_t)(int64_t)(av >> s);
}

// Adds n to x if mask is all ones.
static void p521_bg_add_n(uint64_t x[P521_BG_WORDS + 1], uint64_t mask) {
  uint64_t c = 0;
  for (int i = 0; i < P521_BG_WORDS; i++) {
    const unsigned __int128 t =
        (unsigned __int128)x[i] + (kP521BgOrder[i] & mask) + c;
    x[i] = (uint64_t)t;
    c = (uint64_t)(t >> 64);
  }
  x[P521_BG_WORDS] += c;
}

// Sets out = k * x^-1 mod n and returns 1, or returns 0 if x is zero (or, not
// expected to happen, if the GCD did not finish within P521_BG_MAX_ROUNDS).
// Both x and k must be reduced (less than n). Variable time in x.
static int p521_scalar_inv_bingcd_scaled(uint64_t out[P521_BG_WORDS],
                                         const uint64_t x[P521_BG_WORDS],
                                         const uint64_t k[P521_BG_WORDS]) {
  uint64_t a[P521_BG_WORDS], b[P521_BG_WORDS];
  uint64_t u[P521_BG_WORDS + 1] = {0}, v[P521_BG_WORDS + 1] = {0};
  for (int i = 0; i < P521_BG_WORDS; i++) {
    a[i] = x[i];
    b[i] = kP521BgOrder[i];
    u[i] = k[i];
  }
  if (p521_bg_is_zero(a, P521_BG_WORDS)) {
    return 0;
  }

  int len = P521_BG_WORDS;  // a and b fit in their first len words
  int64_t pm[4] = {0, 0, 0, 0};  // factors of the previous round, not applied
  int pending = 0;
  for (int round = 0; round < P521_BG_MAX_ROUNDS; round++) {
    if (p521_bg_is_zero(a, len)) {
      break;
    }
    uint64_t a_approx, b_approx;
    p521_bg_approx(a, b, len, &a_approx, &b_approx);
    int64_t m[4];
    p521_bg_steps(a_approx, b_approx, m);
    int neg_a, neg_b;
    len = p521_bg_apply(a, b, m, len, &neg_a, &neg_b);
    if (neg_a) {
      m[0] = -m[0];
      m[1] = -m[1];
    }
    if (neg_b) {
      m[2] = -m[2];
      m[3] = -m[3];
    }
    if (!pending) {
      for (int i = 0; i < 4; i++) {
        pm[i] = m[i];
      }
      pending = 1;
      continue;
    }
    // The factors of both rounds, m * pm, scaled by 2^(2s).
    const int64_t c[4] = {
        m[0] * pm[0] + m[1] * pm[2], m[0] * pm[1] + m[1] * pm[3],
        m[2] * pm[0] + m[3] * pm[2], m[2] * pm[1] + m[3] * pm[3]};
    p521_bg_apply_uv(u, v, c);
    pending = 0;
  }
  if (!p521_bg_is_zero(a, len)) {
    return 0;
  }
  if (pending) {
    // A last round alone: its factors scaled by 2^s more divide by 2^(2s).
    for (int i = 0; i < 4; i++) {
      pm[i] = (int64_t)((uint64_t)pm[i] << P521_BG_ROUND);
    }
    p521_bg_apply_uv(u, v, pm);
  }

  // b = 1 and v = k / x in (-2n, n), brought to [0, n).
  p521_bg_add_n(v, (uint64_t)((int64_t)v[P521_BG_WORDS] >> 63));
  p521_bg_add_n(v, (uint64_t)((int64_t)v[P521_BG_WORDS] >> 63));
  for (int i = 0; i < P521_BG_WORDS; i++) {
    out[i] = v[i];
  }
  return 1;
}

#endif  // __SIZEOF_INT128__

#endif  // OPENSSL_HEADER_EC_P521_SCALAR_INV_BINGCD_H
