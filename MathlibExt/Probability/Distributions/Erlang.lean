/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Exponential
public import MathlibExt.Probability.Distributions.Gamma

/-! # The Erlang law of a sum of independent exponentials -/

@[expose] public section

open MeasureTheory

namespace ProbabilityTheory

/-- The sum of a nonempty finite family of independent exponentials with common rate `r > 0`
is gamma with shape equal to the number of summands and rate `r` (the Erlang distribution). -/
theorem iIndepFun.hasLaw_sum_expMeasure {ι Ω : Type*} [Fintype ι] [Nonempty ι]
    [MeasurableSpace Ω] {μ : Measure Ω} {X : ι → Ω → ℝ} {r : ℝ} (hr : 0 < r)
    (hind : iIndepFun X μ) (hlaw : ∀ i, HasLaw (X i) (expMeasure r) μ) :
    HasLaw (fun ω ↦ ∑ i, X i ω) (gammaMeasure (Fintype.card ι) r) μ := by
  have : IsProbabilityMeasure μ := hind.isProbabilityMeasure
  have hs : AEMeasurable (∑ i, X i) μ :=
    Finset.aemeasurable_sum _ fun i _ ↦ (hlaw i).aemeasurable
  have : IsProbabilityMeasure (μ.map (∑ i, X i)) := inferInstance
  have hn : 0 < Fintype.card ι := Fintype.card_pos
  have hshape : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr hn
  have hmgf (i : ι) : mgf (X i) μ = mgf id (gammaMeasure 1 r) := by
    rw [← mgf_id_map (hlaw i).aemeasurable, (hlaw i).map_eq, expMeasure]
  have hmap : μ.map (∑ i, X i) = gammaMeasure (Fintype.card ι) r := by
    apply eq_gammaMeasure_of_mgf_eq hshape hr
    funext t
    rw [mgf_id_map hs, hind.mgf_sum₀ (fun i ↦ (hlaw i).aemeasurable)]
    simp only [hmgf, Finset.prod_const, Finset.card_univ]
    by_cases ht : t < r
    · rw [mgf_gammaMeasure_of_lt zero_lt_one hr ht, mgf_gammaMeasure_of_lt hshape hr ht,
        Real.rpow_one, Real.rpow_natCast]
    · have hzero (a : ℝ) (ha : 0 < a) : mgf id (gammaMeasure a r) t = 0 :=
        mgf_undef (X := id) (not_integrable_exp_mul_gammaMeasure ha hr (le_of_not_gt ht))
      rw [hzero 1 zero_lt_one, hzero _ hshape, zero_pow hn.ne']
  have heq : (fun ω ↦ ∑ i, X i ω) = ∑ i, X i := by
    funext ω
    rw [Finset.sum_apply]
  rw [heq]
  exact ⟨hs, hmap⟩

end ProbabilityTheory
