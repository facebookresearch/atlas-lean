/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the LICENSE file in the root directory
of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.JQContinuumGrid
public import MathlibExt.GameTheory.MechanismDesign.TriangularValueLaw
public import Mathlib.MeasureTheory.Constructions.Pi

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Virtual values of the triangular continuum approximants

For a triangular value law, the slope of its raw revenue curve is the top value on the
low-quantile branch and the negative scale on the other branch. We map the canonical
Stieltjes triangle through that virtual-value rule. On nonnegative thresholds the finite
product is exactly the probability that all independent virtual values are below the
threshold or at it. No auction optimality statement is used.
-/

@[expose] public section

open Real Set Filter Topology Finset MeasureTheory
open scoped ENNReal

namespace MathlibExt.GameTheory.MechanismDesign.AnonymousPricingConstant

open SingleItemPricing

/-- The virtual value of a triangular buyer, using the top value at its atom. -/
noncomputable def triangularVirtualValue (θ : TriParam) (x : ℝ) : ℝ :=
  if θ.v ≤ x then θ.v else -θ.r

/-- The raw revenue curve has the claimed derivative on either open quantile branch. -/
theorem hasDerivAt_triLaw_revenueCurve (θ : TriParam) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hk : q ≠ θ.r / (θ.v + θ.r)) :
    HasDerivAt (revenueCurve (triLaw θ))
      (if q < θ.r / (θ.v + θ.r) then θ.v else -θ.r) q := by
  have hp := add_pos θ.v_pos θ.r_pos
  rcases lt_or_gt_of_ne hk with h | h
  · rw [ite_eq_left h]
    have he : revenueCurve (triLaw θ) =ᶠ[𝓝 q] (fun t : ℝ => θ.v * t) := by
      filter_upwards [gt_mem_nhds h, lt_mem_nhds hq0, gt_mem_nhds hq1] with t ht ht0 ht1
      rw [revenueCurve_triLaw θ ht0 ht1.le, min_eq_left]
      linarith [(lt_div_iff₀ hp).mp ht]
    exact (((hasDerivAt_id q).const_mul θ.v).congr_deriv (by simp)).congr_of_eventuallyEq he
  · rw [ite_eq_right h.not_gt]
    have he : revenueCurve (triLaw θ) =ᶠ[𝓝 q] (fun t : ℝ => θ.r * (1 - t)) := by
      filter_upwards [lt_mem_nhds h, lt_mem_nhds hq0, gt_mem_nhds hq1] with t ht ht0 ht1
      rw [revenueCurve_triLaw θ ht0 ht1.le, min_eq_right]
      linarith [(div_lt_iff₀ hp).mp ht]
    exact ((((hasDerivAt_id q).const_sub 1).const_mul θ.r).congr_deriv
      (by simp)).congr_of_eventuallyEq he

/-- At a non-knot quantile the virtual-value rule on values agrees with the raw revenue slope. -/
theorem triangularVirtualValue_quantilePrice (θ : TriParam) {q : ℝ} (hq0 : 0 < q)
    (hq1 : q < 1) (hk : q ≠ θ.r / (θ.v + θ.r)) :
    triangularVirtualValue θ (quantilePrice (triLaw θ) q) = deriv (revenueCurve (triLaw θ)) q := by
  rw [(hasDerivAt_triLaw_revenueCurve θ hq0 hq1 hk).deriv, quantilePrice,
    setOf_le_acceptProb_triLaw θ hq0 hq1.le, csSup_Iic]
  rcases lt_or_gt_of_ne hk with h | h
  · simp [triangularVirtualValue, h, h.le]
  · have hlt : θ.r * (1 - q) / q < θ.v := by
      apply (div_lt_iff₀ hq0).2
      linarith [(div_lt_iff₀ (add_pos θ.v_pos θ.r_pos)).mp h]
    simp [triangularVirtualValue, h.not_gt, h.not_ge, hlt.not_ge]

private lemma measurable_triangularVirtualValue (θ : TriParam) :
    Measurable (triangularVirtualValue θ) :=
  Measurable.ite measurableSet_Ici measurable_const measurable_const

/-- The virtual-value law obtained from the canonical triangular value measure. -/
noncomputable def triangularVirtualLaw (θ : TriParam) : Measure ℝ :=
  (triLaw θ).map (triangularVirtualValue θ)

instance triangularVirtualLaw_isProbabilityMeasure (θ : TriParam) :
    IsProbabilityMeasure (triangularVirtualLaw θ) := by
  constructor
  rw [triangularVirtualLaw,
    Measure.map_apply (measurable_triangularVirtualValue θ) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]

/-- Below the positive atom the CDF is `1 - q`; at and above the atom it is `1`. -/
theorem triangularVirtualLaw_real_Iic (θ : TriParam) {x : ℝ} (hx : 0 ≤ x) :
    (triangularVirtualLaw θ).real (Set.Iic x) =
      if x < θ.v then 1 - θ.r / (θ.v + θ.r) else 1 := by
  have he : -θ.r ≤ x := (neg_nonpos.mpr θ.r_pos.le).trans hx
  rw [triangularVirtualLaw, measureReal_def,
    Measure.map_apply (measurable_triangularVirtualValue θ) measurableSet_Iic]
  by_cases h : x < θ.v
  · rw [ite_eq_left h]
    have hs : triangularVirtualValue θ ⁻¹' Set.Iic x = Set.Iio θ.v := by
      ext u
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_Iio, triangularVirtualValue]
      by_cases hu : θ.v ≤ u
      · simp [hu, h.not_ge, hu.not_gt]
      · simp [hu, he, lt_of_not_ge hu]
    rw [hs, triLaw_Iio, ite_eq_right (lt_irrefl _), ENNReal.toReal_ofReal (triG_nonneg θ.r_pos _),
      triG, max_eq_left θ.v_pos.le]
    have hden := add_pos θ.v_pos θ.r_pos
    field_simp
    ring
  · rw [ite_eq_right h]
    have hs : triangularVirtualValue θ ⁻¹' Set.Iic x = Set.univ := by
      ext u
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_univ, iff_true, triangularVirtualValue]
      split_ifs
      · exact le_of_not_gt h
      · exact he
    rw [hs, measure_univ, ENNReal.toReal_one]

/-- The canonical triangular parameter of a grid buyer. Its top-atom quantile is the one in
Definition 1, since its scale is `exp(ΔR)-1`. -/
noncomputable def contGridTriParam {γ : ℝ} (hγ : 1 ≤ γ) (n k : ℕ) : TriParam :=
  ⟨contGridPrice γ n k, Real.exp (contGridIncrement γ n k) - 1,
    zero_lt_one.trans (contGridPrice_gt hγ n k),
    sub_pos.mpr (Real.one_lt_exp_iff.mpr (contGridIncrement_pos hγ n k))⟩

/-- Independent virtual-value marginals of the finite grid, via the canonical value laws. -/
noncomputable def contGridVirtualLaw {γ : ℝ} (hγ : 1 ≤ γ) (n : ℕ)
    (i : Fin (contGridLast n + 1)) : Measure ℝ :=
  triangularVirtualLaw (contGridTriParam hγ n i)

instance contGridVirtualLaw_isProbabilityMeasure {γ : ℝ} (hγ : 1 ≤ γ) (n : ℕ)
    (i : Fin (contGridLast n + 1)) : IsProbabilityMeasure (contGridVirtualLaw hγ n i) :=
  triangularVirtualLaw_isProbabilityMeasure _

/-- The grid CDF is the probability of the box in which all virtual values are at most `x`. -/
theorem contGridVirtualCDF_eq_joint {γ x : ℝ} (hγ : 1 ≤ γ) (hx : 0 ≤ x) (n : ℕ) :
    contGridVirtualCDF γ n x = (Measure.pi (contGridVirtualLaw hγ n)).real
      (Set.univ.pi (fun _ => Set.Iic x)) := by
  let f (k : ℕ) := (triangularVirtualLaw (contGridTriParam hγ n k)).real (Set.Iic x)
  rw [measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  change contGridVirtualCDF γ n x = ∏ i : Fin (contGridLast n + 1), f i
  rw [Fin.prod_univ_eq_prod_range f (contGridLast n + 1)]
  unfold contGridVirtualCDF contGridActive
  rw [Finset.prod_filter]
  exact Finset.prod_congr rfl fun k _ =>
    (triangularVirtualLaw_real_Iic (contGridTriParam hγ n k) hx).symm

end MathlibExt.GameTheory.MechanismDesign.AnonymousPricingConstant
