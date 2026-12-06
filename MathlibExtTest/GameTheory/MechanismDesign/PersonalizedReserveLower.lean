/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.PersonalizedReserveLower
import MathlibExt.GameTheory.MechanismDesign.TriangularValueLaw
import all MathlibExtTest.GameTheory.MechanismDesign.VirtualRevenueBound

/-! # Client for the eager lower virtual-revenue inequality

Two bidders with the equal-revenue law (the law of `1 / U`; infinite mean). Its raw revenue
curve is identically `1` on `(0, 1]`, so the virtual value `rightSlope` vanishes on `(0, 1)` and
the whole virtual revenue sits in the term `limitAtZero = 1` at quantile `0`. With reserves `1`
(the bottom of the support) the lower inequality gives each bidder an expected payment of at
least `1`, which shows that the `limitAtZero` term is not vacuous. Only this lower bound is
proved here: the client neither computes the expected payment nor claims that every profile pays
`1`. For this law the limit is attained: every posted price `p ≥ 1` earns exactly
`limitAtZero = 1`.
-/

open MeasureTheory Set Filter Topology
open MathlibExt.GameTheory.MechanismDesign MathlibExt.GameTheory.MechanismDesign.PersonalizedReserve
open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
open MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw (rightSlope)

namespace MathlibExtTest.GameTheory.MechanismDesign.PersonalizedReserveLower

/-! ### The equal-revenue law

The law of `1 / U` is the fixture `VirtualRevenueBound.pareto` of the `VirtualRevenueBound`
tests; the facts below are its existing lemmas under this client's names. -/

open MathlibExtTest.GameTheory.MechanismDesign.VirtualRevenueBound in
/-- The law of `1 / U`, `U` uniform on `(0, 1]`. -/
noncomputable def equalRevenue : Measure ℝ := pareto

open MathlibExtTest.GameTheory.MechanismDesign.VirtualRevenueBound

theorem measurable_one_div : Measurable fun u : ℝ => 1 / u := measurable_inv'

theorem equalRevenue_apply {s : Set ℝ} (hs : MeasurableSet s) :
    equalRevenue s = volume ((fun u : ℝ => 1 / u) ⁻¹' s ∩ Ioc 0 1) :=
  pareto_apply hs

instance : IsProbabilityMeasure equalRevenue := inferInstanceAs (IsProbabilityMeasure pareto)

theorem equalRevenue_Iio_zero : equalRevenue (Iio 0) = 0 := pareto_Iio_zero

theorem acceptProb_equalRevenue (p : ℝ) :
    acceptProb equalRevenue p = if p ≤ 1 then 1 else 1 / p := by
  split_ifs with hp
  · exact acceptProb_pareto_of_le hp
  · exact acceptProb_pareto (not_le.mp hp).le

theorem quantilePrice_equalRevenue {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) :
    quantilePrice equalRevenue q = 1 / q :=
  quantilePrice_pareto ⟨hq0, hq1⟩

/-- The equal-revenue law is regular: its raw revenue curve is `1` on `(0, 1]`. -/
theorem isRegular_equalRevenue : IsRegular equalRevenue := isRegular_pareto

theorem revenueCurve_equalRevenue {q : ℝ} (hq : q ∈ Ioc (0 : ℝ) 1) :
    revenueCurve equalRevenue q = 1 :=
  revenueCurve_pareto hq

theorem rightSlope_equalRevenue {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) :
    rightSlope (revenueCurve equalRevenue) q = 0 :=
  rightSlope_pareto hq

theorem integral_rightSlope_equalRevenue {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ∫ q in (0 : ℝ)..s, rightSlope (revenueCurve equalRevenue) q = 0 := by
  have hne : ∀ᵐ q ∂(volume : Measure ℝ), q ≠ 1 := by
    rw [ae_iff]
    simp
  have h : ∫ q in (0 : ℝ)..s, rightSlope (revenueCurve equalRevenue) q =
      ∫ _ in (0 : ℝ)..s, (0 : ℝ) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hne] with q hq hmem
    rw [uIoc_of_le hs.1] at hmem
    exact rightSlope_equalRevenue ⟨hmem.1, lt_of_le_of_ne (hmem.2.trans hs.2) hq⟩
  rw [h, intervalIntegral.integral_zero]

theorem limitAtZero_equalRevenue : limitAtZero (revenueCurve equalRevenue) = 1 :=
  limitAtZero_pareto

theorem quantilePrice_equalRevenue_one : quantilePrice equalRevenue 1 = 1 := by
  rw [quantilePrice_equalRevenue one_pos le_rfl, div_one]

/-- **The endpoint limit is attained for the equal-revenue law.** Every posted price `p ≥ 1`
earns exactly the limiting revenue `limitAtZero = 1` at quantile `0+`. -/
example : limitAtZero (revenueCurve equalRevenue) = 1 ∧
    ∀ p : ℝ, 1 ≤ p → p * acceptProb equalRevenue p = limitAtZero (revenueCurve equalRevenue) := by
  refine ⟨limitAtZero_equalRevenue, fun p hp => ?_⟩
  rw [limitAtZero_equalRevenue, acceptProb_equalRevenue]
  split_ifs with h
  · rw [mul_one]; exact le_antisymm h hp
  · exact mul_one_div_cancel (ne_of_gt (lt_of_lt_of_le one_pos hp))

private noncomputable abbrev ν2 : Fin 2 → Measure ℝ := fun _ => equalRevenue

/-- **Each equal-revenue bidder pays at least `1` in expectation** under reserves `1`, entirely
through the virtual revenue at quantile `0`. -/
theorem one_le_integral_eagerReserve_pay (i : Fin 2) :
    1 ≤ ∫ t, (eagerReserve 2 (fun _ => 1)).pay t i ∂(Measure.pi ν2) := by
  have hr : (0 : Fin 2 → ℝ) ≤ fun _ => 1 := fun _ => zero_le_one
  have h := integral_eagerReserve_pay_ge hr ν2 (i := i) equalRevenue_Iio_zero
    isRegular_equalRevenue (by rw [quantilePrice_equalRevenue_one])
    (integrable_eagerReserve_pay_of_isRegular ν2 (fun _ => equalRevenue_Iio_zero)
      (fun _ => isRegular_equalRevenue) hr i)
  have hzero : ∀ b : Fin 2 → ℝ, ∫ q in (0 : ℝ)..winProb ν2 (fun _ => 1) b i,
      rightSlope (revenueCurve (ν2 i)) q = 0 := fun b =>
    integral_rightSlope_equalRevenue ⟨measureReal_nonneg, measureReal_le_one⟩
  simp only [hzero, integral_zero, add_zero] at h
  rwa [limitAtZero_equalRevenue] at h

/-! ### Triangular laws (an atom at the top value) -/

/-- The bottom of a triangular law's support is below its top value. -/
theorem quantilePrice_triLaw_one_le (θ : TriParam) : quantilePrice (triLaw θ) 1 ≤ θ.v := by
  refine quantilePrice_le_of_acceptProb_lt (triLaw_Iio_zero θ) le_rfl ?_
  rw [acceptProb_triLaw, ite_eq_right (lt_irrefl _), max_eq_left θ.v_pos.le,
    div_lt_one (by linarith [θ.v_pos, θ.r_pos])]
  linarith [θ.v_pos]

/-- **Atomic client.** For independent triangular bidders (each with an atom at its top value)
and reserves at the top values, every hypothesis of the quantile-form lower inequality holds, so
each bidder's expected payment dominates its quantile virtual revenue. -/
example (θ : Fin 3 → TriParam) (i : Fin 3) :
    limitAtZero (revenueCurve (triLaw (θ i))) +
        ∫ q in Ioc (0 : ℝ) 1, rightSlope (revenueCurve (triLaw (θ i))) q *
          SingleParameter.interimAlloc (Measure.pi fun j => triLaw (θ j))
            (eagerReserve 3 fun j => (θ j).v).alloc i (quantilePrice (triLaw (θ i)) q) ≤
      ∫ t, (eagerReserve 3 fun j => (θ j).v).pay t i ∂(Measure.pi fun j => triLaw (θ j)) := by
  have hr : (0 : Fin 3 → ℝ) ≤ fun j => (θ j).v := fun j => (θ j).v_pos.le
  exact integral_eagerReserve_pay_ge_quantile hr (fun j => triLaw (θ j)) (triLaw_Iio_zero _)
    (isRegular_triLaw _) (quantilePrice_triLaw_one_le _)
    (integrable_eagerReserve_pay_of_isRegular _ (fun j => triLaw_Iio_zero _)
      (fun j => isRegular_triLaw _) hr i)

/-! ### Axiom guards -/

/--
info: 'MathlibExt.GameTheory.MechanismDesign.PersonalizedReserve.continuousOn_revenueCurve_Ioo' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PersonalizedReserve.continuousOn_revenueCurve_Ioo

/--
info: 'MathlibExt.GameTheory.MechanismDesign.PersonalizedReserve.quantilePrice_le_of_forall_acceptProb_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PersonalizedReserve.quantilePrice_le_of_forall_acceptProb_le

/--
info: 'MathlibExt.GameTheory.MechanismDesign.PersonalizedReserve.limitAtZero_add_integral_le_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PersonalizedReserve.limitAtZero_add_integral_le_mul

/--
info: 'MathlibExt.GameTheory.MechanismDesign.PersonalizedReserve.integral_eagerReserve_pay_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PersonalizedReserve.integral_eagerReserve_pay_ge

/--
info: 'MathlibExt.GameTheory.MechanismDesign.PersonalizedReserve.integral_eagerReserve_pay_ge_quantile' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PersonalizedReserve.integral_eagerReserve_pay_ge_quantile

/--
info: 'MathlibExt.GameTheory.MechanismDesign.PersonalizedReserve.interimAlloc_eagerReserve' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PersonalizedReserve.interimAlloc_eagerReserve

end MathlibExtTest.GameTheory.MechanismDesign.PersonalizedReserveLower
