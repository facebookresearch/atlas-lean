/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The operator norm bound on the determinant and its equality case

The image of a ball lies in a ball scaled by the operator norm. Their volumes compare the
absolute determinant with a power of the norm, even if the norm comes from no inner product.
-/

public section

open Set Metric MeasureTheory Module

namespace DeterminantNormRigidity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private theorem image_subset (A : E →L[ℝ] E) (r : ℝ) :
    A '' closedBall 0 r ⊆ closedBall 0 (‖A‖ * r) := by
  rintro _ ⟨x, hx, rfl⟩; exact mem_closedBall_zero_iff.mpr (A.le_opNorm_of_le
    (mem_closedBall_zero_iff.mp hx))

/-- **Volume lost between the image of a ball and the ball given by the operator norm.**
Let $A$ be a linear endomorphism of a finite-dimensional real normed space of dimension $d$.
For $r\ge0$ write $B_r$ for the closed ball of radius $r$ about zero. For any additive Haar
measure $\mu$, the measure of $B_{\|A\|r}\setminus A(B_r)$ equals
$(\|A\|^d-|\det A|)\mu(B_r)$.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §8.2, Exercise
8.2.15, p. 33, asks for the determinant bound for matrices. The exact volume difference for
arbitrary norms is derived here. -/
theorem ball_volume_deficit [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] (A : E →L[ℝ] E) {r : ℝ} (hr : 0 ≤ r) :
    μ.real (closedBall 0 (‖A‖ * r) \ A '' closedBall 0 r) =
      (‖A‖ ^ finrank ℝ E - |A.det|) * μ.real (closedBall 0 r) := by
  let _ := FiniteDimensional.proper ℝ E
  have hi := ((isCompact_closedBall (0 : E) r).image A.continuous).measurableSet
  rw [measureReal_sdiff (image_subset A r) hi measure_closedBall_lt_top.ne,
    show μ.real (A '' closedBall 0 r) = |A.det| * μ.real (closedBall 0 r) by
      rw [measureReal_def, μ.addHaar_image_continuousLinearMap, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (abs_nonneg _)]; rfl,
    μ.addHaar_real_closedBall' 0 (mul_nonneg (norm_nonneg _) hr), μ.addHaar_real_closedBall' 0 hr,
    mul_pow]; ring

/-- **Absolute determinant bounded by the dimension power of the operator norm.**
If $A$ is a linear endomorphism of a finite-dimensional real normed space of dimension $d$,
then $|\det A|\le\|A\|^d$. The norm on the operator is induced by the given vector norm.

Source: posed as an exercise in Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/),
§8.2, Exercise 8.2.15, p. 33, for matrices with Euclidean operator norm. The version for any
real norm and the volume proof in place of the suggested column argument are derived here. -/
theorem abs_det_le (A : E →L[ℝ] E) : |A.det| ≤ ‖A‖ ^ finrank ℝ E := by
  let _ := FiniteDimensional.proper ℝ E
  let _ : MeasurableSpace E := borel E
  let _ : BorelSpace E := ⟨rfl⟩
  let μ : Measure E := Measure.addHaar
  have hv : 0 < μ.real (closedBall (0 : E) 1) := ENNReal.toReal_pos
    (measure_closedBall_pos μ 0 zero_lt_one).ne' measure_closedBall_lt_top.ne
  have H := ball_volume_deficit μ A zero_le_one
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left (H ▸ ENNReal.toReal_nonneg) hv)

private theorem image_eq_of_full [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] (A : E →L[ℝ] E) (he : |A.det| = ‖A‖ ^ finrank ℝ E)
    (hA : 0 < ‖A‖) {r : ℝ} (hr : 0 < r) : A '' closedBall 0 r = closedBall 0 (‖A‖ * r) := by
  let _ := FiniteDimensional.proper ℝ E
  have hcl := ((isCompact_closedBall (0 : E) r).image A.continuous).isClosed
  have H := ball_volume_deficit μ A hr.le
  rw [he, sub_self, zero_mul] at H
  have hnull := (measureReal_eq_zero_iff (measure_ne_top_of_subset sdiff_subset
    measure_closedBall_lt_top.ne)).mp H
  refine Subset.antisymm (image_subset A r) ?_
  rw [← closure_ball 0 (mul_pos hA hr).ne']; apply closure_minimal _ hcl
  intro x hx; by_contra hn
  have hp := (isOpen_ball.sdiff hcl).measure_pos μ ⟨x, hx, hn⟩
  exact hp.ne' (measure_mono_null (sdiff_subset_sdiff_left ball_subset_closedBall) hnull)

/-- **Equality in the determinant bound characterizes uniform stretching in every direction.**
For an endomorphism $A$ of a $d$-dimensional real normed space, $|\det A|=\|A\|^d$ holds
exactly when $\|Ax\|=\|A\|\,\|x\|$ for every vector $x$. This includes the zero map and does
not require an inner-product norm.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §8.2, Exercise
8.2.15, p. 33, poses the determinant inequality. The equality criterion is derived here. -/
theorem abs_det_eq_iff (A : E →L[ℝ] E) : |A.det| = ‖A‖ ^ finrank ℝ E ↔
    ∀ x : E, ‖A x‖ = ‖A‖ * ‖x‖ := by
  let _ := FiniteDimensional.proper ℝ E
  let _ : MeasurableSpace E := borel E
  let _ : BorelSpace E := ⟨rfl⟩
  let μ : Measure E := Measure.addHaar
  by_cases h₀ : A = 0
  · subst A; simp [ContinuousLinearMap.det, LinearMap.det_zero]
  have hA : 0 < ‖A‖ := norm_pos_iff.mpr h₀
  constructor
  · intro he x
    have hdet : IsUnit (LinearMap.det A.toLinearMap) := isUnit_iff_ne_zero.mpr fun h => by
      change A.det = 0 at h; rw [h, abs_zero] at he
      exact (pow_pos hA _).ne' he.symm
    have hinj := ((Module.End.isUnit_iff _).mp ((LinearMap.isUnit_iff_isUnit_det _).mpr hdet)).1
    by_cases hx : A x = 0
    · have h : x = 0 := hinj (hx.trans A.map_zero.symm); simp [h]
    let r := ‖A x‖ / ‖A‖
    have hr : 0 < r := div_pos (norm_pos_iff.mpr hx) hA
    have hy : A x ∈ closedBall 0 (‖A‖ * r) := by
      rw [mem_closedBall_zero_iff]; dsimp [r]; field_simp; rfl
    rw [← image_eq_of_full μ A he hA hr] at hy
    obtain ⟨y, hy, heq⟩ := hy
    have h := mem_closedBall_zero_iff.mp (hinj heq ▸ hy : x ∈ closedBall 0 r)
    exact le_antisymm (A.le_opNorm x) (by dsimp [r] at h; nlinarith [(le_div_iff₀ hA).mp h])
  · intro hu
    have hi : Function.Injective A := by
      intro x y he
      have h := hu (x - y); rw [map_sub, he, sub_self, norm_zero] at h
      exact sub_eq_zero.mp (norm_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left hA.ne'))
    have hs := (LinearMap.injective_iff_surjective (f := A.toLinearMap)).mp hi
    have hball : A '' closedBall 0 1 = closedBall 0 (‖A‖ * 1) := by
      refine Subset.antisymm (image_subset A 1) ?_
      intro y hy; obtain ⟨x, rfl⟩ := hs y
      refine ⟨x, mem_closedBall_zero_iff.mpr ?_, rfl⟩
      have h : ‖A x‖ ≤ ‖A‖ * 1 := mem_closedBall_zero_iff.mp hy
      rw [hu] at h; exact le_of_mul_le_mul_left h hA
    have H := ball_volume_deficit μ A zero_le_one
    rw [hball, Set.sdiff_self, measureReal_empty] at H
    have hv : 0 < μ.real (closedBall (0 : E) 1) := ENNReal.toReal_pos
      (measure_closedBall_pos μ 0 zero_lt_one).ne' measure_closedBall_lt_top.ne
    exact (sub_eq_zero.mp ((mul_eq_zero.mp H.symm).resolve_right hv.ne')).symm

end DeterminantNormRigidity
