/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.Random.LocalitySensitiveHashing
public import Mathlib.InformationTheory.Hamming

@[expose] public section

namespace Cslib.Algorithms.Lean.LocalitySensitiveHashing

open MeasureTheory ProbabilityTheory

/-- **Bit sampling for Hamming distance.** For words of positive length `n` over any alphabet,
choose a coordinate uniformly and hash a word by its symbol at that coordinate. The collision
probability is exactly `1 - hammingDist x y / n`. For any real `r₁ < r₂`, the collision
probability is at least `1 - r₁ / n` on pairs at Hamming distance at most `r₁`, and at most
`1 - r₂ / n` on pairs at distance at least `r₂`, including both endpoints.

Positive length ensures a nonempty probability space. Coordinates have their discrete
measurable structure, and decidable equality is used by Mathlib's Hamming distance. The
collision law, measurability, and both bounds apply to arbitrary alphabets. When the alphabet
is finite, these bounds give the existing `IsLocalitySensitive` predicate, whose interface
requires finite hash output; that condition is confined to the final specialization.

Sources: P. Indyk and R. Motwani, *Approximate Nearest Neighbors: Towards Removing the Curse
of Dimensionality*, Proceedings of the 30th ACM Symposium on Theory of Computing, 1998;
J. Leskovec, A. Rajaraman and J. D. Ullman, *Mining of Massive Datasets*, Cambridge University
Press, 2020. -/
theorem_wanted isLocalitySensitive_bitSampling {A : Type*} [DecidableEq A] {n : ℕ}
    (hn : 0 < n) (r₁ r₂ : ℝ) (h₁₂ : r₁ < r₂) :
    letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    let μ := uniformOn (Set.univ : Set (Fin n))
    (∀ x y : Fin n → A,
      (μ {i | x i = y i}).toReal = 1 - (hammingDist x y : ℝ) / n ∧
      MeasurableSet {i | x i = y i} ∧
      ((hammingDist x y : ℝ) ≤ r₁ → 1 - r₁ / n ≤ (μ {i | x i = y i}).toReal) ∧
      (r₂ ≤ (hammingDist x y : ℝ) → (μ {i | x i = y i}).toReal ≤ 1 - r₂ / n)) ∧
    (∀ hA : Finite A,
      letI : Finite A := hA
      IsLocalitySensitive (fun x y : Fin n → A => (hammingDist x y : ℝ))
        μ (fun i x => x i) r₁ r₂ (1 - r₁ / n) (1 - r₂ / n))

end Cslib.Algorithms.Lean.LocalitySensitiveHashing
