/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.SingleItemLowerBounds.TriangularInfLaw
import MathlibExt.GameTheory.MechanismDesign.AnonymousPostedPrice

namespace MathlibExtTest.GameTheory.MechanismDesign.SingleItemLowerBounds.TriangularInfLaw

open Set MeasureTheory Filter Topology
open MathlibExt.GameTheory.MechanismDesign
open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

-- Every price `p ≥ 0` sells with probability `1 / (p + 1)`; at `p = 1` that is `1 / 2`.
example : triangularInfLaw.real (Ici 1) = 1 / 2 := by
  rw [triangularInfLaw_real_Ici (by norm_num)]; norm_num

-- No atoms: the CDF and its left limit agree.
example (t : ℝ) (ht : 0 ≤ t) :
    triangularInfLaw.real (Iic t) = triangularInfLaw.real (Iio t) := by
  rw [triangularInfLaw_real_Iic ht, triangularInfLaw_real_Iio ht]

-- Support `[0, ∞)`: no mass below `0`.
example : triangularInfLaw.real (Iio 0) = 0 := triangularInfLaw_real_Iio_of_nonpos le_rfl

-- Every price earns strictly less than `1`, but prices approach it: the supremum is not attained.
example (p : ℝ) (hp : 0 ≤ p) : p * triangularInfLaw.real (Ici p) < 1 := by
  rw [triangularInfLaw_real_Ici hp]
  rw [mul_one_div, div_lt_one (by linarith)]; linarith

example : (99 : ℝ) / 100 < 100 * triangularInfLaw.real (Ici 100) := by
  rw [triangularInfLaw_real_Ici (by norm_num)]; norm_num

example : IsRegular triangularInfLaw := isRegular_triangularInfLaw

/-! ## The map `u ↦ u / (1 - u)` -/

-- On `[0, 1)` it is the quantile function: the median `1/2` maps to the price `1`.
example : triInfValue (1 / 2) = 1 := by norm_num [triInfValue]

-- At `u = 1` division by zero gives `0`, so the map is not a quantile function there.
example : triInfValue 1 = 0 := by simp [triInfValue]

/-! ## The raw revenue curve -/

example : revenueCurve triangularInfLaw (1 / 2) = 1 / 2 := by
  rw [revenueCurve_triangularInfLaw (by norm_num) (by norm_num)]; norm_num

example : revenueCurve triangularInfLaw 1 = 0 := by
  rw [revenueCurve_triangularInfLaw one_pos le_rfl]; norm_num

-- The raw value at `0` is `0`, not the right limit `1`.
example : revenueCurve triangularInfLaw 0 = 0 ∧ revenueCurve triangularInfLaw 0 ≠ 1 := by
  have h : revenueCurve triangularInfLaw 0 = 0 := by simp [revenueCurve]
  exact ⟨h, by rw [h]; norm_num⟩

example : Tendsto (revenueCurve triangularInfLaw) (𝓝[>] 0) (𝓝 1) := by
  have he : (fun s : ℝ => 1 - s) =ᶠ[𝓝[>] 0] revenueCurve triangularInfLaw := by
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with s hs
    exact (revenueCurve_triangularInfLaw hs.1 hs.2).symm
  have hl : Tendsto (fun s : ℝ => 1 - s) (𝓝 0) (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ)) (f := 𝓝 (0 : ℝ))).sub tendsto_id
    rwa [sub_zero] at h
  exact (hl.mono_left nhdsWithin_le_nhds).congr' he

example : ConcaveOn ℝ (Icc 0 1) (fun q : ℝ => -1 * q + 1) :=
  concaveOn_affine (convex_Icc 0 1) (-1) 1

/-! ## One bidder: the supremum `1` of the posted-price revenue is not attained -/

/-- The expected revenue of the common price `p` against one `TRI(∞)` bidder. -/
noncomputable def oneBidderRevenue (p : ℝ) : ℝ :=
  ∫ v, anonymousReceipt p v ∂Measure.pi (fun _ : Fin 1 => triangularInfLaw)

theorem oneBidderRevenue_eq (p : ℝ) :
    oneBidderRevenue p = p * (1 - triangularInfLaw.real (Iio p)) := by
  rw [oneBidderRevenue, expectedAnonymousRevenue_eq]
  simp

theorem oneBidderRevenue_of_nonneg {p : ℝ} (hp : 0 ≤ p) : oneBidderRevenue p = p / (p + 1) := by
  rw [oneBidderRevenue_eq, triangularInfLaw_real_Iio hp]
  field_simp
  ring

-- Every real price earns strictly less than `1`.
theorem oneBidderRevenue_lt_one (p : ℝ) : oneBidderRevenue p < 1 := by
  rcases le_or_gt 0 p with hp | hp
  · rw [oneBidderRevenue_of_nonneg hp, div_lt_one (by linarith)]; linarith
  · rw [oneBidderRevenue_eq, triangularInfLaw_real_Iio_of_nonpos hp.le]; linarith

-- Every bound below `1` is beaten by the price `2 / (1 - b)`, so `1` is the least upper bound
-- of the revenues of the positive prices.
theorem isLUB_oneBidderRevenue : IsLUB (oneBidderRevenue '' Ioi 0) 1 := by
  refine ⟨?_, fun b hb => ?_⟩
  · rintro _ ⟨p, -, rfl⟩
    exact (oneBidderRevenue_lt_one p).le
  · by_contra hb1
    have hb1 : b < 1 := not_le.mp hb1
    have h1b : 0 < 1 - b := by linarith
    have hp : 0 < 2 / (1 - b) := div_pos two_pos h1b
    have h := hb ⟨_, hp, rfl⟩
    rw [oneBidderRevenue_of_nonneg hp.le] at h
    rw [div_le_iff₀ (by positivity)] at h
    have hx : 2 / (1 - b) * (1 - b) = 2 := div_mul_cancel₀ _ h1b.ne'
    nlinarith

example : ¬ ∃ p, oneBidderRevenue p = 1 := fun ⟨p, hp⟩ => (oneBidderRevenue_lt_one p).ne hp

-- At `p = 2` the revenue is `2/3`, not the `1` that the classical equal-revenue law
-- `1 - 1/p` on `[1, ∞)` earns at every price.
example : oneBidderRevenue 2 = 2 / 3 ∧ oneBidderRevenue 2 ≠ 1 := by
  have h : oneBidderRevenue 2 = 2 / 3 := by rw [oneBidderRevenue_of_nonneg (by norm_num)]; norm_num
  exact ⟨h, by rw [h]; norm_num⟩

/-! ## Axioms -/

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.isRegular_triangularInfLaw' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isRegular_triangularInfLaw

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.revenueCurve_triangularInfLaw' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms revenueCurve_triangularInfLaw


end MathlibExtTest.GameTheory.MechanismDesign.SingleItemLowerBounds.TriangularInfLaw
