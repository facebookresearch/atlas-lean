/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Measure.Real

/-! # The probability of at least one independent event -/

@[expose] public section

open MeasureTheory MeasurableSpace Set

namespace ProbabilityTheory

/-- In a probability space, the probability of the union of a finite selection of mutually
independent measurable events is one minus the product of their failure probabilities. The empty
selection gives zero. Only the selected events need to be measurable in the ambient space.

Sources: derived here from finite independence and complementation; applied in Hukku et al.,
https://doi.org/10.1016/j.ajhg.2022.04.005, Equations 1 and 12. -/
theorem iIndepSet.probReal_biUnion_eq_one_sub_prod {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {A : ι → Set Ω} (h : iIndepSet A μ)
    (s : Finset ι) (hm : ∀ i ∈ s, MeasurableSet (A i)) :
    μ.real (⋃ i ∈ s, A i) = 1 - ∏ i ∈ s, (1 - μ.real (A i)) := by
  have hfail := (iIndepSet_iff A μ).mp h s (f := fun i ↦ (A i)ᶜ) (fun i _ ↦
    (measurableSet_generateFrom (Set.mem_singleton (A i))).compl)
  have hreal := congrArg ENNReal.toReal hfail
  change μ.real (⋂ i ∈ s, (A i)ᶜ) = _ at hreal
  rw [ENNReal.toReal_prod] at hreal
  have hcomp : (⋃ i ∈ s, A i)ᶜ = ⋂ i ∈ s, (A i)ᶜ := by simp
  rw [← hcomp, probReal_compl_eq_one_sub (s.measurableSet_biUnion hm)] at hreal
  have hprod : (∏ i ∈ s, (μ ((A i)ᶜ)).toReal) = ∏ i ∈ s, (1 - μ.real (A i)) :=
    Finset.prod_congr rfl fun i hi ↦ probReal_compl_eq_one_sub (hm i hi)
  rw [hprod] at hreal
  linarith

end ProbabilityTheory
