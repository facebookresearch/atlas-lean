/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Set.Card

/-!
# Number of rectangular perturbations of an n-locus system

For `n ≥ 2` biallelic loci, genotypes are vertices of the `n`-cube `(Fin n → Bool)`.
A rectangle is a 4-set `{s, s^{S₁}, s^{S₂}, s^{S₁ ∪ S₂}}` with `S₁, S₂` disjoint and
nonempty, where `s^{S}` flips the loci in `S`. The `n`-cube contains exactly
`6^n / 8 - 4^{n-1} + 2^{n-3}` rectangles. Each rectangle carries two potential
rectangular perturbations (one per pair of parallel sides). The number of potential
perturbations is twice the number of rectangles, and the number of size-`k` perturbations
is `2^{k-1} * C(n,k) * C(2^{n-k},2)` for `1 ≤ k ≤ n - 1`. A complete check of sign
epistasis (size-1 perturbations) needs `n * C(2^{n-1},2)` expressions (the `k = 1`
instance of the size-`k` count).

Source: K. Crona, "Rank orders and signed interactions in evolutionary biology",
eLife (2020), Results (definition of rectangular perturbation) and Materials and
methods (Theorem 1, Corollary, Lemmas 1 and 2), https://doi.org/10.7554/eLife.51004.
-/

namespace WantedExt.Biology.RectangularPerturbationsWanted

/-- Genotype `s` with the loci in `S` replaced (`false ↔ true`). -/
public def flip {n : ℕ} (s : Fin n → Bool) (S : Finset (Fin n)) : Fin n → Bool :=
  fun i => if i ∈ S then !(s i) else s i

/-- A rectangle of the `n`-cube: a 4-set `{s, s^{S₁}, s^{S₂}, s^{S₁ ∪ S₂}}` with
`S₁, S₂` disjoint and nonempty, where `s^{S}` is `flip s S`. -/
public def IsRectangle (n : ℕ) (R : Finset (Fin n → Bool)) : Prop :=
  ∃ (s : Fin n → Bool) (S1 S2 : Finset (Fin n)),
    S1.Nonempty ∧ S2.Nonempty ∧ Disjoint S1 S2 ∧
    R = {s, flip s S1, flip s S2, flip s (S1 ∪ S2)}

/-- A potential rectangular perturbation: a rectangle `P.1` together with a chosen
direction `P.2` (one of the two disjoint nonempty locus sets, selecting a pair of
parallel sides; in the source, the pair whose fitness signs are compared). -/
public def IsPotentialPerturbation
    (n : ℕ) (P : Finset (Fin n → Bool) × Finset (Fin n)) : Prop :=
  ∃ (s : Fin n → Bool) (S1 S2 : Finset (Fin n)),
    S1.Nonempty ∧ S2.Nonempty ∧ Disjoint S1 S2 ∧
    P.1 = {s, flip s S1, flip s S2, flip s (S1 ∪ S2)} ∧
    (P.2 = S1 ∨ P.2 = S2)

/-- **Number of potential rectangular perturbations** (Crona 2020, Theorem 1,
Corollary, Lemmas 1-2). For `n ≥ 2`, the number of potential rectangular
perturbations of an `n`-locus system is `2 * (6^n / 8 - 4^{n-1} + 2^{n-3})`, and for
`1 ≤ k ≤ n - 1` the number of potential perturbations of size `k` is
`2^{k-1} * C(n,k) * C(2^{n-k},2)`; the `n`-cube contains exactly
`6^n / 8 - 4^{n-1} + 2^{n-3}` rectangles. Here a perturbation is counted as a
rectangle plus a chosen direction, so the total is twice the number of rectangles. The
rational identities are written with `4^n / 4` for `4^{n-1}` and `2^n / 8` for `2^{n-3}`
to avoid truncated subtraction; the source states the theorem for `n ≥ 3`. The Corollary
(`n * C(2^{n-1},2)` sign-epistasis expressions) is the `k = 1` instance of the
size-`k` count: `2^0 * C(n,1) * C(2^{n-1},2) = n * C(2^{n-1},2)`, valid since
`1 ≤ n - 1` when `n ≥ 2`.

Source: K. Crona, "Rank orders and signed interactions in evolutionary biology",
eLife (2020), Materials and methods (Theorem 1, Corollary, Lemmas 1 and 2),
https://doi.org/10.7554/eLife.51004. -/
public theorem_wanted count_eq (n : ℕ) (hn : 2 ≤ n) :
    ((Set.ncard {P : Finset (Fin n → Bool) × Finset (Fin n) |
      IsPotentialPerturbation n P}) : ℚ)
      = 2 * ((6 : ℚ) ^ n / 8 - (4 : ℚ) ^ n / 4 + (2 : ℚ) ^ n / 8)
    ∧ (∀ k : ℕ, 1 ≤ k → k ≤ n - 1 →
      Set.ncard {P : Finset (Fin n → Bool) × Finset (Fin n) |
        IsPotentialPerturbation n P ∧ P.2.card = k}
      = 2 ^ (k - 1) * Nat.choose n k * Nat.choose (2 ^ (n - k)) 2)
    ∧ ((Set.ncard {R : Finset (Fin n → Bool) | IsRectangle n R}) : ℚ)
      = (6 : ℚ) ^ n / 8 - (4 : ℚ) ^ n / 4 + (2 : ℚ) ^ n / 8

end WantedExt.Biology.RectangularPerturbationsWanted
