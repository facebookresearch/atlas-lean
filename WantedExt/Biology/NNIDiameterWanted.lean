/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Domains.Biology.Phylogenetics.NumberedNetworkSpace
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic

/-! # NNI diameter bounds for tiers of unrooted phylogenetic networks -/

@[expose] public section

namespace WantedExt.Biology.NNIDiameterWanted

/-- **NNI diameter bounds for network tiers.** For `ℓ = |X| ≥ 3` and `i ≥ 1`, with
`n = 2 (ℓ + i - 1)`, tier `i` has at least `(ℓ + i - 3)! / (i - 1)!` networks,
and tier one has at least `(ℓ - 2)! 2^(ℓ - 3)`. Every NNI ball of radius `m` has
at most `6^(n + 10m)` networks. The finite NNI diameter `Δ` satisfies
`6^(n + 10Δ) ≥ (n/2 - 2)! / (i - 1)!`, the displayed logarithmic lower bound,
and `Δ ≤ 3n + choose (n/2 + i - 1) 2 - 2`. For all natural `p ≤ q`, the distance
using NNI and triangle moves between tiers `p` and `q` is at most
`6ℓ + 7q - p - 8 + choose (ℓ + 2q - 2) 2`.

Counts are of leaf-label-preserving isomorphism classes. Factorial ratios are
cross-multiplied by their positive denominators, without rounding. Extended graph
distance and the equality `ediam = Δ` record finiteness without assigning zero to
unreachable pairs. `Real.logb 6` has the convention `logb 6 0 = 0`.

Sources: A. Francis, K. T. Huber, V. Moulton and T. Wu, "Bounds for phylogenetic
network space metrics", Journal of Mathematical Biology 76 (2018), 1229–1248,
Lemmas 1–6, Propositions 1–3, Theorems 1–3 and Corollaries 2–4,
https://doi.org/10.1007/s00285-017-1171-0. -/
public theorem_wanted nniDiameter_bounds (X : Type) [Fintype X]
    (hX : 3 ≤ Fintype.card X) (i : ℕ) (hi : 1 ≤ i) :
    let ℓ := Fintype.card X
    let n := 2 * (ℓ + i - 1)
    (tier X i).Finite ∧
    ((ℓ + i - 3).factorial : ℕ∞) ≤ (tier X i).encard * (i - 1).factorial ∧
    (((ℓ - 2).factorial * 2 ^ (ℓ - 3) : ℕ) : ℕ∞) ≤ (tier X 1).encard ∧
    (∀ (N : tier X i) (m : ℕ),
      {M : tier X i | (tierGraph X i).edist N M ≤ m}.encard ≤
        ((6 ^ (n + 10 * m) : ℕ) : ℕ∞)) ∧
    (∃ Δ : ℕ, (tierGraph X i).ediam = Δ ∧
      (n / 2 - 2).factorial ≤ 6 ^ (n + 10 * Δ) * (i - 1).factorial ∧
      (1 / 20 : ℝ) *
        (((n : ℝ) - 3) * Real.logb 6 ((n : ℝ) / 2 - 2) -
          (2 * (i : ℝ) - 1) * Real.logb 6 ((i : ℝ) - 1) -
          ((n : ℝ) - 2 * (i : ℝ)) * Real.logb 6 (Real.exp 1) - 2 * (n : ℝ)) ≤
        (Δ : ℝ) ∧
      Δ ≤ 3 * n + (n / 2 + i - 1).choose 2 - 2) ∧
    ∀ (p q : ℕ), p ≤ q → ∀ (N : tier X p) (M : tier X q),
      (networkGraph X).edist N.val M.val ≤
        ((6 * ℓ + 7 * q - p - 8 + (ℓ + 2 * q - 2).choose 2 : ℕ) : ℕ∞)

end WantedExt.Biology.NNIDiameterWanted
