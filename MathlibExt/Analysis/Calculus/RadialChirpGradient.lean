/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The gradient of a radial chirp near its center

In a nontrivial real Hilbert space, the gradient attains every vector on each positive-radius
punctured ball about zero, although the function is quadratically small there. The oscillation
already occurs on individual rays.
-/

public section

open Set Real Filter Asymptotics
open scoped Topology ContDiff

namespace RadialChirpGradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "chirp" => (fun x : E => ‖x‖ ^ 2 * sin ((‖x‖ ^ 2)⁻¹))

/-- **Derivative of a quadratically damped radial oscillation.**
In a real inner product space, let $F(0)=0$ and $F(x)=q\sin(1/q)$ away from zero, where
$q=\|x\|^2$. Its Fréchet derivative at zero is zero. At $x\ne0$ it sends $v$ to
$2[\sin(1/q)-(1/q)\cos(1/q)]\langle x,v\rangle$.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §8.4, Exercise
8.4.1, p. 50, asks for differentiability at the origin and failure of continuous
differentiability for this planar function. The derivative formula in a real inner product
space is derived here. -/
theorem derivative (x : E) :
    HasFDerivAt chirp ((2 * (sin ((‖x‖ ^ 2)⁻¹) - (‖x‖ ^ 2)⁻¹ * cos ((‖x‖ ^ 2)⁻¹))) •
      innerSL ℝ x) x := by
  by_cases hx : x = 0
  · subst x; simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      inv_zero, sin_zero, zero_mul, sub_zero, mul_zero, zero_smul]
    rw [hasFDerivAt_iff_isLittleO, isLittleO_iff]; intro ε hε
    refine Metric.eventually_nhds_iff.mpr ⟨ε, hε, fun y hy => ?_⟩
    simp only [dist_zero_right] at hy
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
      sub_zero, zero_apply, norm_mul, Real.norm_eq_abs, abs_pow,
      abs_norm]
    calc
      ‖y‖ ^ 2 * |sin ((‖y‖ ^ 2)⁻¹)| ≤ ‖y‖ ^ 2 * 1 :=
        mul_le_mul_of_nonneg_left (abs_sin_le_one _) (sq_nonneg _)
      _ ≤ ε * ‖y‖ := by nlinarith [mul_le_mul_of_nonneg_right hy.le (norm_nonneg y)]
  · let q := ‖x‖ ^ 2
    have hq : q ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
    have hs : HasDerivAt (fun t : ℝ => t * sin t⁻¹) (sin q⁻¹ - q⁻¹ * cos q⁻¹) q := by
      convert ((hasDerivAt_id q).fun_mul (((hasDerivAt_id q).inv hq).sin)) using 1
      · rfl
      · change sin q⁻¹ - q⁻¹ * cos q⁻¹ = 1 * sin q⁻¹ + q * (cos q⁻¹ * (-1 / q ^ 2))
        field_simp; ring
    apply (hs.comp_hasFDerivAt x (hasStrictFDerivAt_norm_sq x).hasFDerivAt).congr_fderiv
    ext z; simp [q, two_smul, smul_apply]; ring

private theorem phase_hit (B k : ℝ) (hB : 0 < B) : ∃ s > B,
    2 * (sin s - s * cos s) / √s = k := by
  let g (t : ℝ) := 2 * (sin t - t * cos t) / √t
  obtain ⟨n, hn⟩ := exists_nat_gt ((B + k ^ 2) / (2 * π))
  let a : ℝ := (n : ℝ) * (2 * π)
  have ha : B + k ^ 2 < a := (div_lt_iff₀ (by positivity : 0 < 2 * π)).mp hn
  have haB : B < a := by linarith [sq_nonneg k]
  have ha0 := hB.trans haB
  have hs : sin a = 0 := by
    rw [show a = (↑(2*n) : ℝ) * π by dsimp [a]; push_cast; ring, sin_nat_mul_pi]
  have hco : cos a = 1 := by
    rw [show a = (↑(2*n) : ℝ) * π by dsimp [a]; push_cast; ring, cos_nat_mul_pi, pow_mul]
    norm_num
  have evalA : g a = -(2 * √a) := by
    dsimp [g]; rw [hs, hco]; field_simp; nlinarith [sq_sqrt ha0.le]
  have evalB : g (a+π) = 2 * √(a+π) := by
    dsimp [g]; rw [sin_add_pi, cos_add_pi, hs, hco]; field_simp
    nlinarith [sq_sqrt (show 0 ≤ a+π by linarith [pi_pos])]
  have hlarge : |k| < √a := (lt_sqrt (abs_nonneg _)).mpr (by rw [sq_abs]; linarith)
  have hc : ContinuousOn g (Icc a (a+π)) := by
    exact ContinuousOn.div (by fun_prop) continuous_sqrt.continuousOn
      (fun t ht => (sqrt_pos.mpr (ha0.trans_le ht.1)).ne')
  obtain ⟨s, hs', he⟩ := intermediate_value_Icc (show a ≤ a+π by linarith [pi_pos]) hc
    (show k ∈ Icc (g a) (g (a+π)) by
      rw [evalA, evalB]; constructor
      · linarith [neg_le_abs k, sqrt_nonneg a]
      · linarith [le_abs_self k, sqrt_le_sqrt (show a ≤ a+π by linarith [pi_pos]), sqrt_nonneg a])
  exact ⟨s, haB.trans_le hs'.1, he⟩

/-- **Every radial gradient value occurs on arbitrarily short rays.**
Let $E$ be a real Hilbert space, $u$ a unit vector and $F(x)=\|x\|^2\sin(1/\|x\|^2)$ for
$x\ne0$, with $F(0)=0$. For every $\varepsilon>0$ and every real $k$ there is a radius
$0<r<\varepsilon$ with $\nabla F(ru)=ku$. Both signs are attained along the same ray.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §8.4, Exercise
8.4.1, p. 50, asks for the planar failure of continuous differentiability. Exact attainment
of every radial coefficient on each short ray is derived here. -/
theorem ray_surjective [CompleteSpace E] (u : E) (hu : ‖u‖ = 1) (k : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ r ∈ Ioo 0 ε, gradient chirp (r • u) = k • u := by
  obtain ⟨s, hs, hit⟩ := phase_hit (ε⁻¹ ^ 2) k (by positivity)
  have hs0 : 0 < s := (sq_nonneg _).trans_lt hs
  have ht := sqrt_pos.mpr hs0
  let r := (√s)⁻¹
  have hr : 0 < r := inv_pos.mpr ht
  have he : r < ε := (inv_lt_comm₀ ht hε).mpr ((lt_sqrt (inv_nonneg.mpr hε.le)).mpr hs)
  have hn : (‖r • u‖ ^ 2)⁻¹ = s := by
    rw [norm_smul, hu, mul_one, Real.norm_eq_abs, abs_of_pos hr]; simp [r, inv_pow, sq_sqrt hs0.le]
  refine ⟨r, ⟨hr, he⟩, HasGradientAt.gradient ?_⟩
  apply hasGradientAt_iff_hasFDerivAt.mpr
  apply (derivative (r • u)).congr_fderiv
  rw [hn]; ext v
  simp only [smul_apply, innerSL_apply_apply, InnerProductSpace.toDual_apply_apply,
    real_inner_smul_left, smul_eq_mul]
  rw [← hit]; dsimp [r]; ring

/-- **The gradient maps each punctured ball about zero onto the whole space.**
On a nontrivial real Hilbert space, the function $F(x)=\|x\|^2\sin(1/\|x\|^2)$, extended by
zero at the origin, is smooth away from zero. The gradient maps each punctured ball centered
at zero onto the entire space. In particular $F$ is not continuously differentiable at zero.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §8.4, Exercise
8.4.1, p. 50, poses differentiability at the origin but not continuous differentiability for
the planar example. Surjectivity on each punctured ball and the Hilbert-space version are
derived here. -/
theorem gradient_image [CompleteSpace E] [Nontrivial E] {ε : ℝ} (hε : 0 < ε) :
    gradient chirp '' (Metric.ball (0 : E) ε \ {0}) = univ ∧
      (∀ x : E, x ≠ 0 → ContDiffAt ℝ ∞ chirp x) ∧ ¬ ContDiffAt ℝ 1 chirp (0 : E) := by
  have surj {δ : ℝ} (hδ : 0 < δ) (w : E) : ∃ x, (0 < ‖x‖ ∧ ‖x‖ < δ) ∧ gradient chirp x = w := by
    obtain ⟨u, hu, hw⟩ : ∃ u : E, ‖u‖ = 1 ∧ ‖w‖ • u = w := by
      by_cases h : w = 0
      · obtain ⟨z, hz⟩ := exists_ne (0 : E)
        exact ⟨‖z‖⁻¹ • z, norm_smul_inv_norm hz, by simp [h]⟩
      · exact ⟨‖w‖⁻¹ • w, norm_smul_inv_norm h, smul_inv_smul₀ (norm_ne_zero_iff.mpr h) w⟩
    obtain ⟨r, hr, he⟩ := ray_surjective u hu ‖w‖ hδ
    exact ⟨r • u, by simpa [norm_smul, hu, abs_of_pos hr.1, Real.norm_eq_abs] using hr, he.trans hw⟩
  refine ⟨eq_univ_of_forall (fun w => ?_), fun x hx => ?_, ?_⟩
  · obtain ⟨x, ⟨hx, hδ⟩, he⟩ := surj hε w
    exact ⟨x, ⟨by simpa [Metric.mem_ball] using hδ, by simpa using (norm_pos_iff.mp hx)⟩, he⟩
  · have hs := (contDiff_id.norm_sq ℝ (n := ∞) (E := E)).contDiffAt (x := x)
    exact hs.mul (hs.inv (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))).sin
  · intro h
    have hcg : ContinuousAt (gradient chirp) (0 : E) :=
      (InnerProductSpace.toDual ℝ E).symm.continuousAt.comp (h.continuousAt_fderiv one_ne_zero)
    obtain ⟨z, hz⟩ := exists_ne (gradient chirp (0 : E))
    have hn := hcg.tendsto.eventually
      (isOpen_ne.mem_nhds (show gradient chirp (0 : E) ≠ z from hz.symm))
    obtain ⟨δ, hδ, hd⟩ := Metric.eventually_nhds_iff.mp hn
    obtain ⟨x, ⟨_, hx⟩, he⟩ := surj hδ z
    exact hd (by simpa using hx) he

end RadialChirpGradient
