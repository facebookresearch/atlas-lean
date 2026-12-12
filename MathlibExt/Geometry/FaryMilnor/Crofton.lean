/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.FaryMilnor.SphereMeasure
public import MathlibExt.Geometry.FaryMilnor.Crofton.Maxima
public import MathlibExt.Geometry.FaryMilnor.Crofton.Tangent

/-!
# Milnor's integral formula: the bound on maxima

For a smooth knot `r`, the average over the unit sphere of the number of strict local maxima of
the height `⟪v, r⟫` is at most `totalCurvature r / (2π)`: compare the maxima with the sign drops
of `⟪v, T⟫` along finer and finer grids of the unit tangent `T`, each drop being a lune of area
twice the angle between consecutive grid tangents, and bound the angles by the length of the
tangent indicatrix, which is the total curvature.
-/

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory
open scoped Real ContDiff
open MathlibExt.Geometry.FaryMilnorWanted.Geometry.FaryMilnorProblem

namespace MathlibExt.Geometry.FaryMilnor

open scoped ENNReal

namespace Crofton

/-! ### Regularity of a smooth knot -/

section Regularity

variable {r : ℝ → Space}

private theorem knot_contDiff_three (hr : IsSmoothKnot r) : ContDiff ℝ 3 r :=
  hr.smooth.of_le le_top

private theorem knot_differentiable (hr : IsSmoothKnot r) : Differentiable ℝ r :=
  (knot_contDiff_three hr).differentiable (by norm_num)

private theorem knot_differentiable_deriv (hr : IsSmoothKnot r) : Differentiable ℝ (deriv r) :=
  ((knot_contDiff_three hr).deriv' (n := 2)).differentiable (by norm_num)

private theorem knot_continuous_deriv (hr : IsSmoothKnot r) : Continuous (deriv r) :=
  (knot_differentiable_deriv hr).continuous

private theorem knot_continuous_deriv_deriv (hr : IsSmoothKnot r) :
    Continuous (deriv (deriv r)) :=
  (((knot_contDiff_three hr).deriv' (n := 2)).deriv' (n := 1)).continuous

private theorem knot_analyticAt_deriv (hr : IsSmoothKnot r) (t : ℝ) :
    AnalyticAt ℝ (deriv r) t :=
  hr.smooth.contDiffAt.analyticAt.deriv

private theorem knot_periodic_deriv (hr : IsSmoothKnot r) :
    Function.Periodic (deriv r) period := by
  intro t
  have h : (fun s ↦ r (s + period)) = r := funext hr.periodic
  rw [← deriv_comp_add_const, h]

private theorem knot_deriv_ne_zero (hr : IsSmoothKnot r) (t : ℝ) : deriv r t ≠ 0 :=
  hr.regular t

private theorem period_pos : 0 < period := by
  unfold period; positivity

end Regularity

/-! ### Lunes and drops -/

/-- **Lune.** For vectors `u, w` of `ℝ³`, the set of unit vectors `v` with
`⟪v, u⟫ > 0 ≥ ⟪v, w⟫`. -/
private def lune (u w : Space) : Set (Metric.sphere (0 : Space) 1) :=
  {v | 0 < inner ℝ (v : Space) u ∧ inner ℝ (v : Space) w ≤ 0}

private theorem measurableSet_lune (u w : Space) : MeasurableSet (lune u w) :=
  (measurableSet_lt (f := fun _ ↦ (0 : ℝ))
      (g := fun v : Metric.sphere (0 : Space) 1 ↦ inner ℝ (v : Space) u) measurable_const
      (continuous_subtype_val.inner continuous_const).measurable).inter
    (measurableSet_le (f := fun v : Metric.sphere (0 : Space) 1 ↦ inner ℝ (v : Space) w)
      (g := fun _ ↦ (0 : ℝ)) (continuous_subtype_val.inner continuous_const).measurable
      measurable_const)

/-- **Drops of a height derivative.** For a curve `r`, `N : ℕ` and a unit vector `v`, the number
of `k < N` such that `v` lies in the lune of the unit tangents at the consecutive grid points
`2πk/N` and `2π(k+1)/N`, as an extended nonnegative real. -/
private def drops (r : ℝ → Space) (N : ℕ) (v : Metric.sphere (0 : Space) 1) : ℝ≥0∞ :=
  ∑ k ∈ Finset.range N, (lune (unitTangent r (gridPoint period N k))
    (unitTangent r (gridPoint period N (k + 1)))).indicator 1 v

private theorem measurable_drops (r : ℝ → Space) (N : ℕ) : Measurable (drops r N) :=
  Finset.measurable_sum _ fun _ _ ↦ measurable_one.indicator (measurableSet_lune _ _)

/-- The integral of the number of drops is twice the sum of the angles between consecutive grid
tangents. -/
private theorem lintegral_drops {r : ℝ → Space} (hr : IsSmoothKnot r) (N : ℕ) :
    ∫⁻ v, drops r N v ∂sphereMeasure = ∑ k ∈ Finset.range N,
      ENNReal.ofReal (2 * InnerProductGeometry.angle (unitTangent r (gridPoint period N k))
        (unitTangent r (gridPoint period N (k + 1)))) := by
  unfold drops
  rw [lintegral_finsetSum _ fun _ _ ↦ measurable_one.indicator (measurableSet_lune _ _)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [lintegral_indicator_one (measurableSet_lune _ _), lune,
    sphereMeasure_lune (norm_unitTangent (knot_deriv_ne_zero hr _))
      (norm_unitTangent (knot_deriv_ne_zero hr _))]

/-! ### Maxima versus drops -/

private theorem mem_lune_unitTangent_iff {r : ℝ → Space} (hr : IsSmoothKnot r) (s t : ℝ)
    (v : Metric.sphere (0 : Space) 1) :
    v ∈ lune (unitTangent r s) (unitTangent r t) ↔
      0 < inner ℝ (v : Space) (deriv r s) ∧ inner ℝ (v : Space) (deriv r t) ≤ 0 := by
  have hs : 0 < ‖deriv r s‖⁻¹ := inv_pos.2 (norm_pos_iff.2 (knot_deriv_ne_zero hr s))
  have ht : 0 < ‖deriv r t‖⁻¹ := inv_pos.2 (norm_pos_iff.2 (knot_deriv_ne_zero hr t))
  simp only [lune, unitTangent, mem_ofPred_eq, inner_smul_right]
  rw [mul_pos_iff_of_pos_left hs]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, by nlinarith⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, mul_nonpos_of_nonneg_of_nonpos ht.le h2⟩

private theorem drops_eq_card {r : ℝ → Space} (hr : IsSmoothKnot r) (N : ℕ)
    (v : Metric.sphere (0 : Space) 1) :
    drops r N v = (((Finset.range N).filter fun k ↦
      0 < inner ℝ (v : Space) (deriv r (gridPoint period N k)) ∧
        inner ℝ (v : Space) (deriv r (gridPoint period N (k + 1))) ≤ 0).card : ℝ≥0∞) := by
  classical
  unfold drops
  simp only [indicator_apply, Pi.one_apply, mem_lune_unitTangent_iff hr]
  rw [Finset.sum_boole]

private theorem hasDerivAt_height {r : ℝ → Space} (hr : IsSmoothKnot r) (v : Space) (t : ℝ) :
    HasDerivAt (height r v) (inner ℝ v (deriv r t)) t := by
  have h := ((innerSL ℝ v).hasFDerivAt (x := r t)).comp_hasDerivAt t
    (knot_differentiable hr t).hasDerivAt
  exact h

private theorem deriv_height {r : ℝ → Space} (hr : IsSmoothKnot r) (v : Space) :
    deriv (height r v) = fun t ↦ inner ℝ v (deriv r t) :=
  funext fun t ↦ (hasDerivAt_height hr v t).deriv

/-- At a strict local maximum `a` of a height of a smooth knot, the derivative of the height is
positive just left of `a` and nonpositive on a right half-neighbourhood of `a`. -/
private theorem exists_window_of_isStrictLocalMaxAt {r : ℝ → Space} (hr : IsSmoothKnot r)
    (v : Space) {a : ℝ} (ha : IsStrictLocalMaxAt (height r v) a) :
    ∃ ζ > 0, (∀ t ∈ Ioo (a - ζ) a, 0 < inner ℝ v (deriv r t)) ∧
      ∀ t ∈ Ico a (a + ζ), inner ℝ v (deriv r t) ≤ 0 := by
  have hd : Differentiable ℝ (height r v) := fun t ↦ (hasDerivAt_height hr v t).differentiableAt
  have hc : Continuous (deriv (height r v)) := by
    rw [deriv_height hr v]; exact continuous_const.inner (knot_continuous_deriv hr)
  have han : AnalyticAt ℝ (deriv (height r v)) a := by
    rw [deriv_height hr v]
    exact ((innerSL ℝ v).analyticAt _).comp (knot_analyticAt_deriv hr a)
  obtain ⟨ζ, hζ, h1, h2⟩ := exists_sign_window hd hc han ha
  have hmax : IsLocalMax (height r v) a := by
    unfold IsLocalMax IsMaxFilter
    rw [← nhdsNE_sup_pure, eventually_sup]
    exact ⟨ha.mono fun _ h ↦ h.le, eventually_pure.2 le_rfl⟩
  have h0 := hmax.deriv_eq_zero
  rw [deriv_height hr v] at h0 h1 h2
  refine ⟨ζ, hζ, h1, fun t ht ↦ ?_⟩
  rcases ht.1.eq_or_lt with h | h
  · rw [← h]; exact h0.le
  · exact (h2 t ⟨h, ht.2⟩).le

/-- The number of strict local maxima of a height of a smooth knot is at most the lower limit of
the number of drops. -/
private theorem maxCount_le_liminf_drops {r : ℝ → Space} (hr : IsSmoothKnot r)
    (v : Metric.sphere (0 : Space) 1) :
    (maxCount r (v : Space) : ℝ≥0∞) ≤ liminf (fun N ↦ drops r N v) atTop := by
  set S := {t ∈ Ico (0 : ℝ) period | IsStrictLocalMaxAt (height r (v : Space)) t}
  have key : ∀ F : Finset ℝ, (F : Set ℝ) ⊆ S →
      (F.card : ℝ≥0∞) ≤ liminf (fun N ↦ drops r N v) atTop := by
    intro F hF
    refine le_liminf_of_le (by isBoundedDefault) ?_
    have hev := eventually_card_le_card_drops (g := fun t ↦ inner ℝ (v : Space) (deriv r t))
      period_pos (fun t ↦ by simp only [knot_periodic_deriv hr t]) F
      (fun a ha ↦ (hF ha).1)
      (fun a ha ↦ exists_window_of_isStrictLocalMaxAt hr _ (hF ha).2)
    filter_upwards [hev] with N hN
    rw [drops_eq_card hr]
    exact_mod_cast hN
  unfold maxCount
  by_cases hfin : S.Finite
  · rw [hfin.encard_eq_coe_toFinset_card]
    simpa using key hfin.toFinset (by simp)
  · rw [Set.Infinite.encard_eq hfin]
    simp only [ENat.toENNReal_top, top_le_iff]
    refine ENNReal.eq_top_of_forall_nnreal_le fun x ↦ ?_
    obtain ⟨F, hFS, hFc⟩ := Set.Infinite.exists_subset_card_eq hfin ⌈(x : ℝ)⌉₊
    refine le_trans ?_ (key F hFS)
    rw [hFc]
    exact_mod_cast Nat.le_ceil x

/-! ### Angles between grid tangents and the total curvature -/

private theorem continuous_unitTangentDeriv {r : ℝ → Space} (hr : IsSmoothKnot r) :
    Continuous (unitTangentDeriv r) := by
  have hu := knot_continuous_deriv hr
  have hw := knot_continuous_deriv_deriv hr
  have hn : ∀ t, ‖deriv r t‖ ≠ 0 := fun t ↦ norm_ne_zero_iff.2 (knot_deriv_ne_zero hr t)
  unfold unitTangentDeriv
  exact ((hu.norm.inv₀ hn).smul hw).sub
    (((hu.inner hw).div (hu.norm.pow 3) fun t ↦ pow_ne_zero 3 (hn t)).smul hu)

private theorem totalCurvature_eq {r : ℝ → Space} (hr : IsSmoothKnot r) :
    totalCurvature r = ∫ t in (0 : ℝ)..period, ‖unitTangentDeriv r t‖ := by
  unfold totalCurvature
  congr 1
  funext t
  rw [norm_unitTangentDeriv (knot_deriv_ne_zero hr t)]

private theorem gridPoint_succ (N k : ℕ) :
    gridPoint period N (k + 1) = gridPoint period N k + period / N := by
  simp only [gridPoint]; push_cast; ring

private theorem gridPoint_mem {N k : ℕ} (hk : k ≤ N) : gridPoint period N k ∈ Icc 0 period := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [gridPoint, period_pos.le]
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hk' : (k : ℝ) ≤ N := by exact_mod_cast hk
  refine ⟨by unfold gridPoint; have := period_pos; positivity, ?_⟩
  rw [gridPoint, div_le_iff₀ hN']
  exact mul_le_mul_of_nonneg_left hk' period_pos.le

/-- For `N ≥ 1`, the sum of the angles between consecutive grid tangents is at most
`(1 + (M 2π / N)²)` times the total curvature, where `M` bounds `‖T'‖` on one period. -/
private theorem sum_angle_le {r : ℝ → Space} (hr : IsSmoothKnot r) {M : ℝ}
    (hM : ∀ t ∈ Icc 0 period, ‖unitTangentDeriv r t‖ ≤ M) {N : ℕ} (hN : 1 ≤ N) :
    ∑ k ∈ Finset.range N, InnerProductGeometry.angle (unitTangent r (gridPoint period N k))
        (unitTangent r (gridPoint period N (k + 1))) ≤
      (1 + (M * period / N) ^ 2) * totalCurvature r := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hcont := continuous_unitTangentDeriv hr
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun t ↦ ‖unitTangentDeriv r t‖) MeasureTheory.volume
      a b := fun a b ↦ hcont.norm.intervalIntegrable a b
  set L : ℕ → ℝ := fun k ↦
    ∫ t in gridPoint period N k..gridPoint period N (k + 1), ‖unitTangentDeriv r t‖ with hL
  have hstep : ∀ k, gridPoint period N k ≤ gridPoint period N (k + 1) := fun k ↦ by
    rw [gridPoint_succ]; have := period_pos; linarith [div_pos this hN']
  have hL0 : ∀ k, 0 ≤ L k := fun k ↦
    intervalIntegral.integral_nonneg (hstep k) fun _ _ ↦ norm_nonneg _
  have hLM : ∀ k < N, L k ≤ M * period / N := by
    intro k hk
    have h := intervalIntegral.integral_mono_on (hstep k) (hint _ _)
      intervalIntegrable_const
      fun t ht ↦ hM t ⟨(gridPoint_mem hk.le).1.trans ht.1,
        ht.2.trans (gridPoint_mem (Nat.succ_le_of_lt hk)).2⟩
    have h2 : (gridPoint period N (k + 1) - gridPoint period N k) * M = M * period / N := by
      rw [gridPoint_succ]; ring
    rw [intervalIntegral.integral_const, smul_eq_mul, h2] at h
    exact h
  have hchord : ∀ k, ‖unitTangent r (gridPoint period N k) -
      unitTangent r (gridPoint period N (k + 1))‖ ≤ L k := by
    intro k
    rw [norm_sub_rev, ← intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ hasDerivAt_unitTangent (knot_differentiable_deriv hr t)
        (knot_deriv_ne_zero hr t))
      (hcont.intervalIntegrable _ _)]
    exact intervalIntegral.norm_integral_le_integral_norm (hstep k)
  have hangle : ∀ k < N, InnerProductGeometry.angle (unitTangent r (gridPoint period N k))
      (unitTangent r (gridPoint period N (k + 1))) ≤ (1 + (M * period / N) ^ 2) * L k := by
    intro k hk
    refine (angle_le_chord_add_cube (norm_unitTangent (knot_deriv_ne_zero hr _))
      (norm_unitTangent (knot_deriv_ne_zero hr _))).trans ?_
    set c := ‖unitTangent r (gridPoint period N k) - unitTangent r (gridPoint period N (k + 1))‖
    have hc0 : 0 ≤ c := norm_nonneg _
    have hcL := hchord k
    have hc3 : c ^ 3 ≤ L k ^ 3 := pow_le_pow_left₀ hc0 hcL 3
    have hL2 : L k ^ 2 ≤ (M * period / N) ^ 2 := pow_le_pow_left₀ (hL0 k) (hLM k hk) 2
    have : L k ^ 3 ≤ (M * period / N) ^ 2 * L k := by
      rw [pow_succ]; exact mul_le_mul_of_nonneg_right hL2 (hL0 k)
    nlinarith
  calc _ ≤ ∑ k ∈ Finset.range N, (1 + (M * period / N) ^ 2) * L k :=
        Finset.sum_le_sum fun k hk ↦ hangle k (Finset.mem_range.1 hk)
    _ = (1 + (M * period / N) ^ 2) * ∑ k ∈ Finset.range N, L k := by rw [Finset.mul_sum]
    _ = (1 + (M * period / N) ^ 2) * totalCurvature r := by
        rw [hL, intervalIntegral.sum_integral_adjacent_intervals fun k _ ↦ hint _ _,
          totalCurvature_eq hr]
        congr 2
        · simp [gridPoint]
        · simp only [gridPoint]; field_simp

/-- The lower limit of twice the sums of the angles between consecutive grid tangents is at most
twice the total curvature. -/
private theorem liminf_sum_angle_le {r : ℝ → Space} (hr : IsSmoothKnot r) :
    liminf (fun N : ℕ ↦ ∑ k ∈ Finset.range N,
      ENNReal.ofReal (2 * InnerProductGeometry.angle (unitTangent r (gridPoint period N k))
        (unitTangent r (gridPoint period N (k + 1))))) atTop ≤
      ENNReal.ofReal (2 * totalCurvature r) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuous_unitTangentDeriv hr).continuousOn (s := Icc 0 period)
  have hlim : Tendsto (fun N : ℕ ↦ ENNReal.ofReal (2 * ((1 + (M * period / N) ^ 2) *
      totalCurvature r))) atTop (𝓝 (ENNReal.ofReal (2 * totalCurvature r))) := by
    refine ENNReal.tendsto_ofReal ?_
    have h0 := tendsto_const_div_atTop_nhds_zero_nat (M * period)
    have := ((h0.pow 2).const_add 1).mul_const (totalCurvature r) |>.const_mul 2
    simpa using this
  rw [← hlim.liminf_eq]
  refine liminf_le_liminf ?_ (by isBoundedDefault) (by isBoundedDefault)
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ by
    have := InnerProductGeometry.angle_nonneg (unitTangent r (gridPoint period N k))
      (unitTangent r (gridPoint period N (k + 1)))
    positivity]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_angle_le hr hM hN) (by norm_num)

end Crofton

open Crofton

/-- **Milnor's bound.** For a smooth knot `r`, the integral over the unit sphere of the number of
strict local maxima of the height `t ↦ ⟪v, r t⟫` on one period is at most twice the total
curvature of `r`. -/
theorem lintegral_maxCount_le {r : ℝ → Space} (hr : IsSmoothKnot r) :
    ∫⁻ v, maxCount r (v : Space) ∂sphereMeasure ≤ ENNReal.ofReal (2 * totalCurvature r) := by
  calc ∫⁻ v, (maxCount r (v : Space) : ℝ≥0∞) ∂sphereMeasure
      ≤ ∫⁻ v, liminf (fun N ↦ drops r N v) atTop ∂sphereMeasure :=
        lintegral_mono fun v ↦ maxCount_le_liminf_drops hr v
    _ ≤ liminf (fun N ↦ ∫⁻ v, drops r N v ∂sphereMeasure) atTop :=
        lintegral_liminf_le' fun N ↦ (measurable_drops r N).aemeasurable
    _ = liminf (fun N : ℕ ↦ ∑ k ∈ Finset.range N,
          ENNReal.ofReal (2 * InnerProductGeometry.angle (unitTangent r (gridPoint period N k))
            (unitTangent r (gridPoint period N (k + 1))))) atTop := by
        simp_rw [lintegral_drops hr]
    _ ≤ ENNReal.ofReal (2 * totalCurvature r) := liminf_sum_angle_le hr

end MathlibExt.Geometry.FaryMilnor
