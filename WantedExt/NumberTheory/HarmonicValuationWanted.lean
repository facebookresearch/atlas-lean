/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import MathlibExt.NumberTheory.HarmonicValuation

namespace MetaMathlibExt

@[expose] public section




/-- **Lemma 2**: for `1 ≤ k ≤ n`,
`ν₂(E_k(n, n)) ≥ ∑_{i=1}^k (-⌊log₂ n⌋ + ⌊log₂ i⌋)
= -k⌊log₂ n⌋ + (k + 1)⌊log₂ k⌋ - 2(2^{⌊log₂ k⌋} - 1)`.

Source: Lengyel, *On the 2-Adic Valuation of Differences of Harmonic
Numbers*, INTEGERS 24 (2024), Article A27, Lemma 2. -/
public theorem_wanted padicValRat_two_harmonicElemSymm_self_ge (n k : ℕ) (hk : 1 ≤ k)
    (hkn : k ≤ n) :
    ∑ i ∈ Finset.Icc 1 k, (-(Nat.log 2 n : ℤ) + Nat.log 2 i) ≤
        padicValRat 2 (harmonicElemSymm n n k) ∧
      ∑ i ∈ Finset.Icc 1 k, (-(Nat.log 2 n : ℤ) + Nat.log 2 i) =
        -(k * Nat.log 2 n : ℤ) + ((k + 1) * Nat.log 2 k - 2 * (2 ^ Nat.log 2 k - 1))

/-- **Corollary 3**: for every `k ≥ 1` there is `n ≥ k` with
`ν₂(E_k(n, n)) = ∑_{i=1}^k (-⌊log₂ n⌋ + ⌊log₂ i⌋)` (equality in Lemma 2).

Source: Lengyel, *On the 2-Adic Valuation of Differences of Harmonic
Numbers*, INTEGERS 24 (2024), Article A27, Corollary 3. -/
public theorem_wanted exists_padicValRat_two_harmonicElemSymm_self_eq (k : ℕ) (hk : 1 ≤ k) :
    ∃ n, k ≤ n ∧ padicValRat 2 (harmonicElemSymm n n k) =
      ∑ i ∈ Finset.Icc 1 k, (-(Nat.log 2 n : ℤ) + Nat.log 2 i)

/-- **Theorem 7**: for positive integers `a ≤ n`, `b`, and `N` with
`ν₂(N) ≥ ⌊log₂ n⌋`,
`ν₂(∑_{m=1}^{⌊n/a⌋} (C(n + N, am) - C(n, am)) 2^{bm}) ≥ ν₂(N) - ⌊log₂ n⌋ + b`.

Source: Lengyel, *On the 2-Adic Valuation of Differences of Harmonic
Numbers*, INTEGERS 24 (2024), Article A27, Theorem 7, equation (5.1). -/
public theorem_wanted padicValInt_two_lacunary_binomial_sum_ge (a b n N : ℕ) (ha : 0 < a)
    (hb : 0 < b) (han : a ≤ n) (hN : 0 < N) (hv : Nat.log 2 n ≤ padicValNat 2 N) :
    (padicValNat 2 N : ℤ) - Nat.log 2 n + b ≤
      padicValInt 2 (∑ m ∈ Finset.Icc 1 (n / a),
        (((n + N).choose (a * m) : ℤ) - (n.choose (a * m) : ℤ)) * 2 ^ (b * m))

end

end MetaMathlibExt
