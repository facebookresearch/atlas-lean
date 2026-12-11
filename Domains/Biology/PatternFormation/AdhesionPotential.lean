/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PatternFormation.KineticAdhesion
public import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The adhesion potential, convolution, and velocity boundary

The radial potential need not be differentiable at the origin or at the sensing sphere.
Neither exceptional set affects convolution with a Lebesgue density in positive dimension.
-/

@[expose] public section

open MeasureTheory Metric Set Filter Topology InnerProductSpace
open scoped RealInnerProductSpace Gradient
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)

namespace KineticAdhesion

variable {d : ℕ}

/-- `Hᵣ(z) = (r |Bᵣ|)⁻¹ ∫_{min(|z|,r)}^r F(s) ds`, where `Bᵣ` is the open Euclidean ball.
For positive sensing radius the potential vanishes outside the ball, including its boundary.

Sources: Zhigun and Rajendran, arXiv:2308.05676v2, (3.2). -/
noncomputable def adhesionPotential (r : ℝ) (F : ℝ → ℝ) (z : E d) : ℝ :=
  (r * volume.real (ball (0 : E d) r))⁻¹ * ∫ s in min ‖z‖ r..r, F s

private noncomputable def kernel (r : ℝ) (F : ℝ → ℝ) (z : E d) :=
  if ‖z‖ < r then (-(r * volume.real (ball (0 : E d) r))⁻¹ * F ‖z‖) • (‖z‖⁻¹ • z) else 0

private theorem norm_derivative {z : E d} (hz : z ≠ 0) :
    HasFDerivAt (fun y : E d => ‖y‖) (‖z‖⁻¹ • innerSL ℝ z) z := by
  have h := (hasStrictFDerivAt_norm_sq z).hasFDerivAt.sqrt (pow_ne_zero 2 (norm_ne_zero_iff.mpr hz))
  convert h using 1
  · funext y
    simp
  · ext y
    simp [two_smul, Real.sqrt_sq (norm_nonneg z)]
    ring

private theorem gradient_inside {r : ℝ} {F : ℝ → ℝ} (hF : ContinuousOn F (Icc 0 r))
    {z : E d} (hz : z ≠ 0) (hzi : ‖z‖ < r) :
    gradient (adhesionPotential r F) z = kernel r F z := by
  let k := (r * volume.real (ball (0 : E d) r))⁻¹
  have hz' : ‖z‖ ∈ Ioo 0 r := ⟨norm_pos_iff.mpr hz, hzi⟩
  have hO := hF.mono Ioo_subset_Icc_self
  have hI : IntervalIntegrable F volume ‖z‖ r :=
    (hF.mono (Icc_subset_Icc_left (norm_nonneg z))).intervalIntegrable_of_Icc hzi.le
  have hftc := intervalIntegral.integral_hasDerivAt_left hI
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo hO _ hz')
    (hO.continuousAt (isOpen_Ioo.mem_nhds hz'))
  have hloc : adhesionPotential r F =ᶠ[𝓝 z] (fun y : E d => k * ∫ s in ‖y‖..r, F s) := by
    filter_upwards [continuous_norm.continuousAt.eventually_lt continuousAt_const hzi] with y hy
    simp only [adhesionPotential, min_eq_left hy.le, k]
  rw [hloc.gradient_eq, kernel, if_pos hzi]
  apply HasGradientAt.gradient
  apply hasGradientAt_iff_hasFDerivAt.mpr
  apply ((hftc.comp_hasFDerivAt z (norm_derivative hz)).const_mul k).congr_fderiv
  ext y
  simp [k, real_inner_smul_left, InnerProductSpace.toDual_apply_apply, mul_assoc]

private theorem gradient_ae {r : ℝ} (hr : 0 < r) {F : ℝ → ℝ} (hF : ContinuousOn F (Icc 0 r))
    (hd : 0 < d) : ∀ᵐ z : E d, gradient (adhesionPotential r F) z = kernel r F z := by
  letI : NeZero d := ⟨hd.ne'⟩
  have h0 : ∀ᵐ z : E d, z ∉ ({0} : Set (E d)) := by
    rw [ae_iff]; simpa using (measure_singleton (μ := (volume : Measure (E d))) (0 : E d))
  have hs : ∀ᵐ z : E d, z ∉ sphere (0 : E d) r := by
    rw [ae_iff]; simpa using (volume.addHaar_sphere_of_ne_zero (0 : E d) hr.ne')
  filter_upwards [h0, hs] with z hz hs'
  have hzr : ‖z‖ ≠ r := by simpa [mem_sphere] using hs'
  rcases lt_or_gt_of_ne hzr with hlt | hgt
  · exact gradient_inside hF (by simpa using hz) hlt
  · have he : adhesionPotential r F =ᶠ[𝓝 z] (fun _ : E d => (0 : ℝ)) := by
      filter_upwards [continuousAt_const.eventually_lt continuous_norm.continuousAt hgt] with y hy
      simp [adhesionPotential, min_eq_right hy.le]
    simp [he.gradient_eq, kernel, not_lt_of_ge hgt.le]

/-- In positive dimension with `r > 0` and `F` continuous on `[0,r]`, the convolution
`∫ u(x−z) ∇Hᵣ(z) dz` equals the adhesion velocity `Aᵣu(x)`. The gradient is computed from the
radial potential; no differentiability or assigned force value is needed at zero or on `Sᵣ`.
The equality of Bochner integrals also holds under their zero convention off the integrable domain.

Sources: Zhigun and Rajendran, arXiv:2308.05676v2, (3.2), (3.4), (3.16)–(3.17). -/
theorem gradient_convolution_eq_adhesion (hd : 0 < d) {r : ℝ} (hr : 0 < r) {F : ℝ → ℝ}
    (hF : ContinuousOn F (Icc 0 r)) (u : E d → ℝ) (x : E d) :
    (∫ z, u (x - z) • gradient (adhesionPotential r F) z) = adhesionVelocity r F u x := by
  let k := (r * volume.real (ball (0 : E d) r))⁻¹
  calc
    _ = ∫ z, u (x - z) • kernel r F z := by
      apply integral_congr_ae
      filter_upwards [gradient_ae hr hF hd] with z hz
      rw [hz]
    _ = ∫ z, u (x - -z) • kernel r F (-z) := (integral_neg_eq_self _ volume).symm
    _ = ∫ z, (ball (0 : E d) r).indicator
        (fun y => k • ((u (x + y) * F ‖y‖) • (‖y‖⁻¹ • y))) z := by
      apply integral_congr_ae
      filter_upwards with z
      by_cases hz : ‖z‖ < r
      · have hb : z ∈ ball (0 : E d) r := by simpa using hz
        simp [kernel, hz, hb, k, smul_smul, mul_assoc, mul_left_comm, mul_comm]
      · have hb : z ∉ ball (0 : E d) r := by simpa using hz
        simp [kernel, hz, hb]
    _ = _ := by rw [integral_indicator measurableSet_ball, integral_smul]; rfl

/-- **Inward drift on the unit velocity sphere.** In positive dimension suppose `r > 0`, `F` is
continuous on `[0,r]`, the nonnegative Lebesgue density `u` is integrable with integral one,
`χ ≥ 0`, and `G ≥ 0` bounds `‖∇Hᵣ‖` throughout the open sensing ball. If `χG ≤ a`, then at
every `x` and every `v` of norm one the outward component `⟪−av + χ Aᵣu(x), v⟫` is nonpositive.
Thus uniform bounds on the strength and force give the sufficient boundary criterion; this is
an estimate, not a well-posedness assertion for the kinetic boundary-value problem.

Sources: Zhigun and Rajendran, arXiv:2308.05676v2, (3.5), (3.10)–(3.11), (3.17). -/
theorem boundary_drift_nonpositive (hd : 0 < d) {r : ℝ} (hr : 0 < r) {F : ℝ → ℝ}
    (hF : ContinuousOn F (Icc 0 r)) {u : E d → ℝ} (hu : Integrable u)
    (hu0 : ∀ x, 0 ≤ u x) (hm : ∫ x, u x = 1) {χ G a : ℝ} (hχ : 0 ≤ χ) (hG : 0 ≤ G)
    (hbound : ∀ z ∈ ball (0 : E d) r, ‖gradient (adhesionPotential r F) z‖ ≤ G)
    (ha : χ * G ≤ a) (x v : E d) (hv : ‖v‖ = 1) :
    ⟪(-a) • v + χ • adhesionVelocity r F u x, v⟫_ℝ ≤ 0 := by
  have hglob : ∀ᵐ z : E d, ‖gradient (adhesionPotential r F) z‖ ≤ G := by
    filter_upwards [gradient_ae hr hF hd] with z hz
    by_cases hb : z ∈ ball (0 : E d) r
    · exact hbound z hb
    · have hn : ¬ ‖z‖ < r := by simpa using hb
      simpa [hz, kernel, hn] using hG
  have hnorm : ‖adhesionVelocity r F u x‖ ≤ G := by
    rw [← gradient_convolution_eq_adhesion hd hr hF]
    calc
      _ ≤ ∫ z, u (x - z) * G := by
        apply norm_integral_le_of_norm_le ((hu.comp_sub_left x).mul_const G)
        filter_upwards [hglob] with z hz
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hu0 _)]
        exact mul_le_mul_of_nonneg_left hz (hu0 _)
      _ = G := by rw [integral_mul_const, integral_sub_left_eq_self, hm, one_mul]
  have hinner := real_inner_le_norm (adhesionVelocity r F u x) v
  rw [hv, mul_one] at hinner
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hv]
  nlinarith only [mul_le_mul_of_nonneg_left (hinner.trans hnorm) hχ, ha]

end KineticAdhesion
