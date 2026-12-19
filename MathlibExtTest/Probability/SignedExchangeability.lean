/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.SignedExchangeability
import Mathlib.Tactic

/-!
# Finite signed iid mixtures: small samples

For three distinct labels the subset construction has variation nine, while any
representing measure has variation at least eight. These are different assertions.
-/

open MeasureTheory Finset ProbabilityTheory.FiniteExchangeability
open scoped ENNReal
noncomputable section

/-- No loss in variation is needed for a single sampled label. -/
example : (directing (permutationLaw 1)).variation.real Set.univ = 1 := by
  rw [variation_directing_permutation]
  norm_num [sum_range_succ, Nat.choose, Nat.factorial]

/-- For three labels the alternating sub-sample weights have total absolute mass nine. -/
private theorem triple_subset_cost : (directing (permutationLaw 3)).variation.real Set.univ = 9 := by
  rw [variation_directing_permutation]
  norm_num [sum_range_succ, Nat.choose, Nat.factorial]

/-- No representation of this three-label law has variation below eight. -/
example (ξ : SignedMeasure (ProbabilityMeasure (Fin 3)))
    (h : ∀ B : Set (Fin 3 → Fin 3), MeasurableSet B → (permutationLaw 3).real B =
      ∫ᵛ ν, (Measure.pi fun _ : Fin 3 ↦ (ν : Measure (Fin 3))).real B ∂<•ξ) :
    8 ≤ ξ.variation.real Set.univ := by
  have b := variation_ge_of_distinct (permutationLaw 3) permutationLaw_bijective ξ h
  norm_num [Nat.factorial] at b
  exact b

/-- An ordinary probability mixing law cannot represent two labels drawn without replacement. -/
private theorem no_positive_prior (ρ : ProbabilityMeasure (ProbabilityMeasure (Fin 2))) :
    ¬∀ B : Set (Fin 2 → Fin 2), MeasurableSet B → (permutationLaw 2).real B =
      ∫ ν : ProbabilityMeasure (Fin 2), (Measure.pi fun _ : Fin 2 ↦ (ν : Measure (Fin 2))).real B
        ∂(ρ : Measure (ProbabilityMeasure (Fin 2))) := by
  intro h
  let ξ := (ρ : Measure (ProbabilityMeasure (Fin 2))).toSignedMeasure
  have hξ : ξ.variation.real Set.univ = 1 := by simp [ξ]
  have low : (3 : ℝ) ≤ 1 := least_variation_two.2 ⟨ξ, hξ, fun B hB ↦ by simpa [ξ] using h B hB⟩
  norm_num at low

/-- The directing measure genuinely reproduces the event that all three observations differ. -/
example : (∫ᵛ ν, (Measure.pi fun _ : Fin 3 ↦ (ν : Measure (Fin 3))).real
    {g : Fin 3 → Fin 3 | Function.Bijective g} ∂<•directing (permutationLaw 3)) = 1 := by
  rw [← signed_iid_representation (permutationLaw 3) permutationLaw_invariant
    (Set.Finite.measurableSet (Set.toFinite _))]
  exact permutationLaw_bijective
