/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Differentiating a sine-modulated Gaussian integral

The exponential of sine and its first two derivatives are uniformly bounded. Consequently an
integrable weight supplies a single dominating function for each differentiation, including
when the measure on the line has infinite total mass.
-/

public section

open MeasureTheory Set Filter
open scoped Topology

namespace Real

local notation "profile" => (fun t : ℝ ↦ Real.exp (Real.sin t))
local notation "slope" => (fun t : ℝ ↦ Real.exp (Real.sin t) * Real.cos t)
local notation "curvature" =>
  (fun t : ℝ ↦ Real.exp (Real.sin t) * (Real.cos t ^ 2 - Real.sin t))

private lemma hasDerivAt_profile (t : ℝ) : HasDerivAt profile (slope t) t :=
  (hasDerivAt_sin t).exp

private lemma hasDerivAt_slope (t : ℝ) : HasDerivAt slope (curvature t) t := by
  convert (hasDerivAt_profile t).mul (hasDerivAt_cos t) using 1
  ring

private lemma profile_bound (t : ℝ) : ‖profile t‖ ≤ exp 1 := by
  simpa only [norm_of_nonneg (exp_pos _).le] using exp_le_exp.mpr (sin_le_one t)

private lemma slope_bound (t : ℝ) : ‖slope t‖ ≤ exp 1 := calc
  _ = ‖profile t‖ * |cos t| := norm_mul _ _
  _ ≤ exp 1 * 1 := mul_le_mul (profile_bound t) (abs_cos_le_one t) (abs_nonneg _) (exp_pos _).le
  _ = _ := mul_one _

private lemma curvature_bound (t : ℝ) : ‖curvature t‖ ≤ exp 1 * 2 := by
  have hs : |cos t ^ 2 - sin t| ≤ 2 := calc
    _ ≤ |cos t ^ 2| + |sin t| := abs_sub _ _
    _ ≤ 1 + 1 := by
      gcongr
      · rw [abs_pow]
        exact pow_le_one₀ (abs_nonneg _) (abs_cos_le_one _)
      · exact abs_sin_le_one _
    _ = _ := by norm_num
  exact (norm_mul _ _).le.trans
    (mul_le_mul (profile_bound t) hs (abs_nonneg _) (exp_pos _).le)

private lemma weighted_deriv {μ : Measure ℝ} {w k d : ℝ → ℝ} (hw : Integrable w μ)
    (hk : Continuous k) (hd : Continuous d) (hkd : ∀ t, HasDerivAt k (d t) t)
    {A B : ℝ} (hA : ∀ t, ‖k t‖ ≤ A) (hB : ∀ t, ‖d t‖ ≤ B) (x : ℝ) :
    Integrable (fun y ↦ w y * d (x + y)) μ ∧
      HasDerivAt (fun z ↦ ∫ y, w y * k (z + y) ∂μ) (∫ y, w y * d (x + y) ∂μ) x := by
  have hm (z : ℝ) : AEStronglyMeasurable (fun y ↦ k (z + y)) μ :=
    (hk.comp (continuous_const.add continuous_id)).aestronglyMeasurable
  have hdmeas := (hd.comp (continuous_const.add continuous_id) :
    Continuous (fun y ↦ d (x + y))).aestronglyMeasurable (μ := μ)
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun z y ↦ w y * k (z + y))
    (F' := fun z y ↦ w y * d (z + y)) (s := univ) (bound := fun y ↦ ‖w y‖ * B) univ_mem
    (Eventually.of_forall fun z ↦ hw.1.mul (hm z))
    (hw.mul_bdd (hm x) (Eventually.of_forall fun y ↦ hA (x + y))) (hw.1.mul hdmeas) ?_
    (hw.norm.mul_const B) ?_
  · exact Eventually.of_forall fun y z _ ↦ by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hB (z + y)) (norm_nonneg _)
  · exact Eventually.of_forall fun y z _ ↦ by
      simpa using ((hkd (z + y)).comp z ((hasDerivAt_id z).add_const y)).const_mul (w y)

/-- **First derivative of a translated exponential sine profile with an integrable weight.**
Let $w$ be real and integrable for a Borel measure $\mu$ on $\mathbb R$. For each $x$, the
function $y\mapsto w(y)e^{\sin(x+y)}\cos(x+y)$ is integrable. Its integral is the derivative
at $x$ of $z\mapsto\int w(y)e^{\sin(z+y)}\,d\mu(y)$.

Source: derived here. The specific Gaussian-weight case for Lebesgue measure is posed as an
exercise in Richard F. Bass, *Real Analysis for Graduate Students*, version 5.0, §7.5,
Exercise 7.32, p. 69, https://bass.math.uconn.edu/. -/
theorem hasDerivAt_weighted_exp_sin {μ : Measure ℝ} {w : ℝ → ℝ} (hw : Integrable w μ) (x : ℝ) :
    Integrable (fun y ↦ w y * slope (x + y)) μ ∧
      HasDerivAt (fun z ↦ ∫ y, w y * profile (z + y) ∂μ) (∫ y, w y * slope (x + y) ∂μ) x :=
  weighted_deriv hw (by fun_prop) (by fun_prop) hasDerivAt_profile profile_bound slope_bound x

/-- **A second derivative formula for the weighted exponential sine integral.**
With $w$ integrable for a Borel measure $\mu$ on $\mathbb R$, the function
$F(x)=\int w(y)e^{\sin(x+y)}\,d\mu(y)$ is twice differentiable at every $x$. Its second
derivative integrates $w(y)e^{\sin(x+y)}(\cos^2(x+y)-\sin(x+y))$, an integrable function of $y$.

Source: derived here. The first derivative for the Gaussian weight, not this second derivative
or the general weight, is posed as an exercise in Richard F. Bass, *Real Analysis for Graduate
Students*, version 5.0, §7.5, Exercise 7.32, p. 69, https://bass.math.uconn.edu/. -/
theorem hasDerivAt_deriv_weighted_exp_sin {μ : Measure ℝ} {w : ℝ → ℝ} (hw : Integrable w μ)
    (x : ℝ) : Integrable (fun y ↦ w y * curvature (x + y)) μ ∧
      HasDerivAt (deriv (fun z ↦ ∫ y, w y * profile (z + y) ∂μ))
        (∫ y, w y * curvature (x + y) ∂μ) x := by
  have he : deriv (fun z ↦ ∫ y, w y * profile (z + y) ∂μ) =
      fun z ↦ ∫ y, w y * slope (z + y) ∂μ :=
    funext fun z ↦ (hasDerivAt_weighted_exp_sin hw z).2.deriv
  rw [he]
  exact weighted_deriv hw (by fun_prop) (by fun_prop) hasDerivAt_slope slope_bound curvature_bound x

/-- **Derivative of the sine-modulated Gaussian integral on the real line.**
For every real $x$, the function $F(x)=\int_{\mathbb R}\exp(-y^2+\sin(x+y))\,dy$ has
derivative $\int_{\mathbb R}\cos(x+y)\exp(-y^2+\sin(x+y))\,dy$, with Lebesgue measure.

Source: posed as an exercise in Richard F. Bass, *Real Analysis for Graduate Students*,
version 5.0, §7.5, Exercise 7.32, p. 69, https://bass.math.uconn.edu/. -/
theorem hasDerivAt_gaussian_exp_sin (x : ℝ) :
    HasDerivAt (fun z : ℝ ↦ ∫ y : ℝ, exp (-(y ^ 2) + sin (z + y)))
      (∫ y : ℝ, exp (-(y ^ 2) + sin (x + y)) * cos (x + y)) x := by
  have hw : Integrable (fun y : ℝ ↦ exp (-(y ^ 2))) := by
    simpa using integrable_exp_neg_mul_sq (b := 1) zero_lt_one
  simpa only [exp_add, mul_assoc] using (hasDerivAt_weighted_exp_sin hw x).2

end Real
