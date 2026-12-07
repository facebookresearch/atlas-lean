/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.PPML.ShareDivision

namespace Cslib.Crypto.PPML.ShareDivision

/-- **Exact arithmetic right shift of two additive shares.** For `0 < s < ℓ` and
`a₀ + a₁ = a` in `ZMod (2 ^ ℓ)`, arithmetic right shift is `rdiv x ((2 : ℤ) ^ s)`:
divide the signed two's-complement lift by `2 ^ s`, rounding toward negative infinity,
then reduce modulo `2 ^ ℓ`. The unsigned low part of share `aᵦ` is `aᵦ.val % 2 ^ s`.

The signed wrap-around correction `corr a a₀ a₁` is `-1` when `a` is negative and both
shares are nonnegative, `1` when `a` is nonnegative and both shares are negative, and
`0` otherwise; negativity means the unsigned lift is at least `2 ^ (ℓ - 1)`.
The sum of the shifted shares, `corr · 2 ^ (ℓ - s)`, and the low-part carry equals
the shift of `a` exactly, for every pair of shares, with no failure event or `±1` error.
This is the power-of-two specialization of `rdiv_add_rdiv_add_correction`.

Source: Rathee et al., *CrypTFlow2: Practical 2-Party Secure Inference*,
[arXiv:2010.06457v1](https://arxiv.org/abs/2010.06457v1), rendered p. 8,
§4.1.1, Corollary 4.2 and Algorithm 5; ACM CCS 2020, DOI 10.1145/3372297.3417274. -/
public theorem_wanted rdiv_pow_two_add_rdiv_pow_two_add_correction
    (ℓ s : ℕ) (hs : 0 < s) (hsℓ : s < ℓ) (a a₀ a₁ : ZMod (2 ^ ℓ))
    (ha : a₀ + a₁ = a) :
    rdiv a₀ ((2 : ℤ) ^ s) + rdiv a₁ ((2 : ℤ) ^ s) +
        ((corr a a₀ a₁ * (2 : ℤ) ^ (ℓ - s) +
          (if 2 ^ s ≤ a₀.val % 2 ^ s + a₁.val % 2 ^ s then 1 else 0) : ℤ) :
          ZMod (2 ^ ℓ)) =
      rdiv a ((2 : ℤ) ^ s)

end Cslib.Crypto.PPML.ShareDivision
