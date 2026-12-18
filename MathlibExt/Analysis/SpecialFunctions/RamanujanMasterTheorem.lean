/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Exponential
import MathlibExt.Analysis.Complex.PeriodicEntire
import MathlibExt.Analysis.Complex.RectangleIntegralMulInvSubSq
import Mathlib.Analysis.MellinInversion
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.Polynomial
import MathlibExt.Analysis.MellinInversePowerOfLinear

/-!
# Ramanujan's master theorem

Smooth `F(t)` by integrating `F(tu)` against `u^m exp(-u)`, choosing `m` so that
`Re s < m + 1`. The Mellin–Barnes kernel of the smoothed function is
`Γ(-z) Γ(z + m + 1) φ(z)`. For `0 < t < 1`, shifting the contour across the nonnegative
integers recovers the smoothed series term by term. Exponential decay on the original
vertical line gives analyticity in `log t`, extending the identity to every `t > 0`.
Fourier inversion in the logarithmic variable then recovers the Mellin transform;
Fubini's theorem removes the smoothing factor `Γ(m + 1 - s)`.
-/

namespace MetaMathlibExt

open Complex Filter MeasureTheory Set
open scoped Topology FourierTransform

private noncomputable def weight (m : ℕ) (z : ℂ) : ℂ :=
  (ascPochhammer ℂ m).eval (z + 1)

private lemma weight_nat (k m : ℕ) : weight m k * k.factorial = (k + m).factorial := by
  rw [mul_comm, weight]
  exact factorial_mul_ascPochhammer ℂ k m

private noncomputable def barnes (φ : ℂ → ℂ) (m : ℕ) (z : ℂ) : ℂ :=
  Gamma (-z) * Gamma (z + m + 1) * φ z

private lemma gamma_shift (m : ℕ) {z : ℂ} (hz : ∀ j : ℕ, z + j + 1 ≠ 0) :
    Gamma (z + m + 1) = Gamma (z + 1) * weight m z := by
  have hp (j : ℕ) : z + 1 ≠ -(j : ℂ) := by
    intro hj
    apply hz j
    linear_combination hj
  rw [add_right_comm z (m : ℂ) 1, mul_comm, weight]
  exact (div_eq_iff (Gamma_ne_zero hp)).mp (Gamma_add_nat_div_Gamma_eq (z + 1) hp)

private lemma barnes_eq_sin {φ : ℂ → ℂ} {m : ℕ} {z : ℂ} (hz : ∀ j : ℕ, z + j + 1 ≠ 0) :
    barnes φ m z = -((Real.pi : ℂ) / sin (Real.pi * z)) * (weight m z * φ z) := by
  have hr := Gamma_mul_Gamma_one_sub (-z)
  rw [sub_neg_eq_add, add_comm 1, mul_neg, sin_neg, div_neg] at hr
  rw [barnes, gamma_shift _ hz, ← mul_assoc, hr]
  ring

private lemma gamma_diff_pos {z : ℂ} (hz : 0 < z.re) : DifferentiableAt ℂ Gamma z := by
  apply differentiableAt_Gamma
  intro n he
  rw [he] at hz
  have hneg : (n : ℝ) < 0 := by simpa using hz
  exact (not_lt_of_ge (n.cast_nonneg (α := ℝ))) hneg

private lemma barnes_analytic {φ : ℂ → ℂ} {b : ℝ} {m : ℕ} (hm : b ≤ m + (1 : ℝ))
    (hφ : AnalyticOn ℂ φ {z : ℂ | -b < z.re}) :
    AnalyticOnNhd ℂ (barnes φ m) {z : ℂ | -b < z.re ∧ z.re < 0} := by
  have ho : IsOpen {z : ℂ | -b < z.re} := isOpen_lt continuous_const continuous_re
  have ho' : IsOpen {z : ℂ | -b < z.re ∧ z.re < 0} :=
    ho.inter (isOpen_lt continuous_re continuous_const)
  apply DifferentiableOn.analyticOnNhd _ ho'
  intro z hz
  obtain ⟨hl, hr⟩ := hz
  have h₁ := gamma_diff_pos (z := -z) (by simpa using hr)
  have h₂ := gamma_diff_pos (z := z + m + 1) (by simp; linarith)
  have h₃ := (hφ.differentiableOn z hl).differentiableAt (ho.mem_nhds hl)
  exact (((h₁.comp z differentiableAt_id.neg).mul
    (h₂.comp z ((differentiableAt_id.add_const _).add_const _))).mul h₃).differentiableWithinAt

private lemma coefficient_bound {φ : ℂ → ℂ} {b C P : ℝ} (hb : 0 < b)
    (h : ∀ u v : ℝ, -b < u → ‖φ (Complex.mk u v)‖ ≤ C * Real.exp (P * |v|))
    (k : ℕ) : ‖φ (k : ℂ)‖ ≤ C := by
  have he : Complex.mk (k : ℝ) 0 = (k : ℂ) := by apply Complex.ext <;> simp
  simpa [he] using h (k : ℝ) 0 (lt_of_lt_of_le (neg_lt_zero.mpr hb) k.cast_nonneg)

private lemma smoothed_series {φ : ℂ → ℂ} {F : ℝ → ℂ} {C t : ℝ} (m : ℕ)
    (hC : ∀ k : ℕ, ‖φ k‖ ≤ C) (ht : 0 < t) (ht₁ : t < 1)
    (hF : ∀ x : ℝ, 0 < x → HasSum (fun k : ℕ => φ k * (-(x : ℂ)) ^ k / k.factorial) (F x)) :
    HasSum (fun k : ℕ => φ k * weight m k * (-(t : ℂ)) ^ k)
      (∫ u in Ioi (0 : ℝ), (u : ℂ) ^ m * cexp (-(u : ℂ)) * F (t * u)) := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let A (k : ℕ) (u : ℝ) := (u : ℂ) ^ m * cexp (-(u : ℂ)) *
    (φ k * (-((t * u : ℝ) : ℂ)) ^ k / k.factorial)
  let B (k : ℕ) (u : ℝ) := u ^ m * Real.exp (-u) * C * ((t * u) ^ k / k.factorial)
  have hB (u : ℝ) : HasSum (fun k => B k u) (u ^ m * Real.exp (-u) * C * Real.exp (t * u)) := by
    apply HasSum.mul_left
    simpa only [← Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (t * u)
  have hBi : Integrable (fun u => ∑' k, B k u) μ := by
    have e (u : ℝ) : ∑' k, B k u = C * (u ^ m * Real.exp (-(1-t) * u)) := by
      rw [(hB u).tsum_eq]
      rw [show -(1 - t) * u = -u + t * u by ring, Real.exp_add]
      ring
    simp_rw [e]
    apply Integrable.const_mul
    simpa only [μ, IntegrableOn, Real.rpow_natCast, Real.rpow_one] using
      (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (m : ℝ)) (b := 1 - t)
        (by linarith [m.cast_nonneg (α := ℝ)] : -1 < (m : ℝ)) one_pos (sub_pos.mpr ht₁))
  have hdom (k : ℕ) : ∀ᵐ u ∂μ, ‖A k u‖ ≤ B k u := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with u hu
    have hu' : 0 < u := hu
    dsimp [A, B]
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_of_nonneg hu'.le, Complex.norm_exp, neg_re,
      ofReal_re, norm_div, norm_mul, norm_pow, norm_neg, Complex.norm_of_nonneg (mul_pos ht hu').le,
      Complex.norm_natCast]
    rw [mul_div_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hC k) (by positivity))
      (by positivity)
  have hp (k : ℕ) : AEStronglyMeasurable (A k) μ :=
    (show Continuous (A k) by dsimp [A]; fun_prop).aestronglyMeasurable
  have hs := hasSum_integral_of_dominated_convergence B hp hdom
    (.of_forall fun u => (hB u).summable)
    hBi (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu =>
      (hF (t * u) (mul_pos ht hu)).mul_left ((u : ℂ) ^ m * cexp (-(u : ℂ))))
  refine hs.congr_fun (fun k => ?_)
  have he (u : ℝ) : A k u = (φ k * (-(t : ℂ)) ^ k / k.factorial) *
      ((u : ℂ) ^ (m + k) * cexp (-((1 : ℂ) * u))) := by
    simp only [A, ofReal_mul, ← neg_mul, mul_pow, pow_add, one_mul]
    ring
  simp_rw [he, integral_const_mul]
  rw [show (∫ u : ℝ, (u : ℂ) ^ (m + k) * cexp (-((1 : ℂ) * u)) ∂μ) = (m + k).factorial by
    simpa [μ] using
      MellinInversePowerOfLinear.integral_pow_mul_cexp_neg_mul (m+k) (w := 1) (by simp)]
  rw [Nat.add_comm m, ← weight_nat]
  have hk : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  field_simp [hk]

-- Mathlib's Mellin inversion theorem composes the transforms in the opposite order.
-- On a single vertical line, the reverse composition is ordinary Fourier inversion.
private lemma reverse_mellin {G : ℝ → ℂ} {H : ℂ → ℂ} {s : ℂ}
    (hG : ∀ x : ℝ, 0 < x → G x = mellinInv s.re H x)
    (hi : Integrable (fun u : ℝ => Real.exp (-s.re * u) • G (Real.exp (-u))))
    (hH : Integrable (fun y : ℝ => H (s.re + 2 * (Real.pi : ℂ) * y * I)))
    (hc : Continuous (fun y : ℝ => H (s.re + 2 * (Real.pi : ℂ) * y * I))) :
    mellin G s = H s := by
  let B := fun y : ℝ => H (s.re + 2 * (Real.pi : ℂ) * y * I)
  have he (u : ℝ) : Real.exp (-s.re * u) • G (Real.exp (-u)) = (𝓕⁻ B) u := by
    rw [hG _ (Real.exp_pos _), mellinInv_eq_fourierInv _ _ (Real.exp_pos _), Real.log_exp, neg_neg,
      MellinInversePowerOfLinear.ofReal_exp_cpow, Complex.real_smul, smul_eq_mul, ← mul_assoc,
      Complex.ofReal_exp, ← Complex.exp_add]
    rw [show ((-s.re * u : ℝ) : ℂ) + ((-u : ℝ) : ℂ) * -(s.re : ℂ) = 0 by push_cast; ring]
    simp [B]
  have hj : Integrable (𝓕⁻ B) := hi.congr (.of_forall he)
  have hk : Integrable (𝓕 B) := by
    refine hj.comp_neg.congr (.of_forall fun u => ?_)
    simp only [Real.fourierInv_eq_fourier_neg, neg_neg]
  rw [mellin_eq_fourier]
  simp_rw [he]
  rw [hH.fourier_fourierInv_eq hk hc.continuousAt]
  congr 1
  rw [← re_add_im s]
  simp only [add_re, add_im, ofReal_re, ofReal_im, mul_I_re, mul_I_im, neg_zero, add_zero, zero_add]
  push_cast
  field_simp [Real.pi_ne_zero]

-- The Jacobian in a dilation on the positive ray exactly cancels the factor `u`.
private lemma integrate_dilations {w K : ℝ → ℂ} (hw : Measurable w) (hK : Measurable K)
    (hi : IntegrableOn w (Ioi 0)) (hj : IntegrableOn K (Ioi 0)) :
    let A (t u : ℝ) := (u : ℂ) * K u * w (u * t)
    IntegrableOn (fun t => ∫ u in Ioi (0 : ℝ), A t u) (Ioi 0) ∧
      (∫ t in Ioi (0 : ℝ), ∫ u in Ioi (0 : ℝ), A t u) =
        (∫ u in Ioi (0 : ℝ), K u) * ∫ x in Ioi (0 : ℝ), w x := by
  intro A
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  have hm : Measurable (fun p : ℝ × ℝ => A p.1 p.2) := by dsimp [A]; fun_prop
  have hip : Integrable (fun p : ℝ × ℝ => A p.1 p.2) (μ.prod μ) := by
    apply (integrable_prod_iff' hm.aestronglyMeasurable).2
    constructor
    · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with u hu
      have hwu := (integrableOn_Ioi_comp_mul_left_iff w 0 hu).2 (by simpa using hi)
      exact hwu.const_mul _
    · refine (hj.norm.mul_const (∫ x, ‖w x‖ ∂μ)).congr ?_
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with u hu
      have hu' : 0 < u := hu
      simp only [A, norm_mul, Complex.norm_of_nonneg hu'.le, μ, integral_const_mul,
        integral_comp_mul_left_Ioi (fun x => ‖w x‖) 0 hu', mul_zero, smul_eq_mul]
      field_simp [hu'.ne']
  refine ⟨hip.integral_prod_left, (integral_integral_swap hip).trans ?_⟩
  rw [← integral_mul_const]
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
  have hu' : 0 < u := hu
  simp only [A, integral_const_mul, integral_comp_mul_left_Ioi w 0 hu', mul_zero, Complex.real_smul,
    ofReal_inv]
  field_simp [hu'.ne']

private noncomputable def smooth (m : ℕ) (F : ℝ → ℂ) (t : ℝ) : ℂ :=
  ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ m * cexp (-(u : ℂ)) * F (t * u)

private lemma smooth_mellin {F : ℝ → ℂ} (m : ℕ) {s : ℂ} (hF : Measurable F)
    (hi : MellinConvergent F s) (hm : s.re < m + (1 : ℝ)) :
    HasMellin (smooth m F) s (Gamma (m + 1 - s) * mellin F s) := by
  let q : ℂ := m + 1 - s
  have hq : 0 < q.re := by simpa [q] using sub_pos.mpr hm
  let K := fun u : ℝ => (Real.exp (-u) : ℂ) * (u : ℂ) ^ (q - 1)
  let w := fun x : ℝ => (x : ℂ) ^ (s - 1) * F x
  obtain ⟨h₁, h₂⟩ := integrate_dilations (w := w) (K := K) (by dsimp [w]; fun_prop)
    (by dsimp [K]; fun_prop) hi (GammaIntegral_convergent hq)
  have he (t : ℝ) (ht : 0 < t) : (∫ u in Ioi (0 : ℝ), (u : ℂ) * K u * w (u * t)) =
      (t : ℂ) ^ (s - 1) * smooth m F t := by
    rw [smooth, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    have hu' : 0 < u := hu
    have hc : (u : ℂ) ≠ 0 := ofReal_ne_zero.mpr hu'.ne'
    have hp : (u : ℂ) * (u : ℂ) ^ (q - 1) * (u : ℂ) ^ (s - 1) = (u : ℂ) ^ m := by
      calc _ = (u : ℂ) ^ ((1 : ℂ) + (q - 1) + (s - 1)) := by
             rw [cpow_add _ _ hc, cpow_add _ _ hc, cpow_one]
           _ = (u : ℂ) ^ m := by rw [show (1 : ℂ) + (q - 1) + (s - 1) = m by dsimp [q]; ring,
                                          cpow_natCast]
    dsimp only [K, w]
    rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hu'.le ht.le, mul_comm t u,
      Complex.ofReal_exp, Complex.ofReal_neg, ← hp]
    ring
  have hk : (∫ u in Ioi (0 : ℝ), K u) = Gamma q := (Gamma_eq_integral hq).symm
  exact ⟨h₁.congr_fun he measurableSet_Ioi, (setIntegral_congr_fun measurableSet_Ioi he).symm.trans
    (h₂.trans (by rw [hk]; rfl))⟩

-- A uniform Laplace bound for a power of x on the positive half-line.
private lemma pow_exp_bound {r a : ℝ} (hr : 0 ≤ r) (ha : 0 < a) :
    ∃ C : ℝ, ∀ x : ℝ, 0 < x → x ^ r * Real.exp (-a * x) ≤ C := by
  obtain ⟨R, hR⟩ := eventually_atTop.1 <|
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero r a ha).eventually_lt_const one_pos
  have hc : Continuous (fun x : ℝ => x ^ r * Real.exp (-a * x)) :=
    (Real.continuous_rpow_const hr).mul (by fun_prop)
  obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc 0 R) hc.continuousOn
  refine ⟨max D 1, fun x hx => ?_⟩
  rcases le_total R x with h | h
  · exact (hR x h).le.trans (le_max_right _ _)
  · exact (le_abs_self _).trans ((hD x ⟨hx.le, h⟩).trans (le_max_left _ _))

private lemma weighted_laplace {w : ℝ → ℂ} (hw : IntegrableOn w (Ioi 0)) {d : ℂ}
    (hd : 0 ≤ d.re) : DifferentiableOn ℂ
      (fun z : ℂ => ∫ x in Ioi (0 : ℝ), cexp (-(z * x)) * (x : ℂ) ^ d * w x)
      {z | 0 < z.re} := by
  intro z hz
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  have ha : 0 < z.re / 2 := half_pos hz
  let U := {y : ℂ | z.re / 2 < y.re}
  have hU : U ∈ 𝓝 z := (isOpen_lt continuous_const continuous_re).mem_nhds (half_lt_self hz)
  let A (y : ℂ) (x : ℝ) := cexp (-(y * x)) * (x : ℂ) ^ d * w x
  let D (y : ℂ) (x : ℝ) := -(x : ℂ) * A y x
  have hA (y : ℂ) : AEStronglyMeasurable (A y) μ :=
    (show Measurable (fun x : ℝ => cexp (-(y * x)) * (x : ℂ) ^ d) by
      fun_prop).aestronglyMeasurable.mul hw.1
  obtain ⟨C, hC⟩ := pow_exp_bound hd ha
  obtain ⟨C', hC'⟩ := pow_exp_bound (r := d.re + 1) (by linarith) ha
  have hnorm {y : ℂ} (hy : y ∈ U) (x : ℝ) (hx : 0 < x) :
      ‖A y x‖ ≤ (x ^ d.re * Real.exp (-(z.re/2) * x)) * ‖w x‖ := by
    dsimp [A]
    rw [norm_mul, norm_mul, norm_exp, norm_cpow_eq_rpow_re_of_pos hx,
      show (-(y * x)).re = -y.re * x by simp, mul_comm (Real.exp _)]
    have hle : -(y.re) ≤ -(z.re/2) := neg_le_neg (le_of_lt hy)
    gcongr
  have hi : Integrable (A z) μ := hw.norm.const_mul C |>.mono' (hA z)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx =>
      (hnorm (y := z) (show z.re / 2 < z.re from half_lt_self hz) x hx).trans
        (mul_le_mul_of_nonneg_right (hC x hx) (norm_nonneg _)))
  have hD (x : ℝ) (y : ℂ) : HasDerivAt (fun y => A y x) (D y x) y := by
    have h :=
      (((((hasDerivAt_id y).mul_const (x : ℂ)).neg.cexp).mul_const ((x : ℂ) ^ d)).mul_const (w x))
    convert h using 1 <;> dsimp [D, A]; ring
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := A) (F' := D) (μ := μ)
    hU (.of_forall hA) hi
    ((show Measurable (fun x : ℝ => -(x : ℂ)) by fun_prop).aestronglyMeasurable.mul (hA z))
    (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx y hy => ?_)
    (hw.norm.const_mul C')
    (.of_forall fun x y _ => hD x y)).2.differentiableAt.differentiableWithinAt
  have hx' : 0 < x := hx
  change ‖-(x : ℂ) * A y x‖ ≤ _
  rw [norm_mul, norm_neg, Complex.norm_of_nonneg hx'.le]
  calc x * ‖A y x‖ ≤ x * (x ^ d.re * Real.exp (-(z.re / 2) * x) * ‖w x‖) := by
          gcongr; exact hnorm hy x hx'
       _ = (x ^ (d.re + 1) * Real.exp (-(z.re / 2) * x)) * ‖w x‖ := by
          rw [Real.rpow_add_one hx'.ne']; ring
       _ ≤ C' * ‖w x‖ := mul_le_mul_of_nonneg_right (hC' x hx') (norm_nonneg _)

private noncomputable def laplaceSmooth (m : ℕ) (F : ℝ → ℂ) (z : ℂ) : ℂ :=
  z ^ (m + 1) * ∫ x in Ioi (0 : ℝ), cexp (-(z * x)) * (x : ℂ) ^ m * F x

private lemma laplaceSmooth_analytic {F : ℝ → ℂ} (m : ℕ) {s : ℂ} (hi : MellinConvergent F s)
    (hm : s.re < m + (1 : ℝ)) : AnalyticOnNhd ℂ (laplaceSmooth m F) {z : ℂ | 0 < z.re} := by
  let d : ℂ := m + 1 - s
  let w := fun x : ℝ => (x : ℂ) ^ (s - 1) * F x
  have hd : 0 ≤ d.re := by simpa [d] using (sub_pos.mpr hm).le
  have he (z : ℂ) : (∫ x in Ioi (0 : ℝ), cexp (-(z * x)) * (x : ℂ) ^ m * F x) =
      ∫ x in Ioi (0 : ℝ), cexp (-(z * x)) * (x : ℂ) ^ d * w x := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hc := ofReal_ne_zero.mpr (ne_of_gt hx)
    have hp : (x : ℂ) ^ d * (x : ℂ) ^ (s - 1) = (x : ℂ) ^ m := by
      rw [← cpow_add _ _ hc, show d + (s - 1) = m by dsimp [d]; ring, cpow_natCast]
    dsimp only [w]
    rw [← hp]; ring
  change AnalyticOnNhd ℂ (fun z : ℂ => z ^ (m + 1) * _) _
  simp_rw [he]
  apply DifferentiableOn.analyticOnNhd _ (isOpen_lt continuous_const continuous_re)
  exact (differentiableOn_id.pow _).mul (weighted_laplace (w := w) hi hd)

private lemma laplaceSmooth_inv {F : ℝ → ℂ} (m : ℕ) {t : ℝ} (ht : 0 < t) :
    laplaceSmooth m F (t : ℂ)⁻¹ = smooth m F t := by
  let f := fun x : ℝ => cexp (-((t : ℂ)⁻¹ * x)) * (x : ℂ) ^ m * F x
  have he : (∫ x in Ioi (0 : ℝ), f (t * x)) = (t : ℂ)⁻¹ * ∫ x in Ioi (0 : ℝ), f x := by
    simpa only [mul_zero, Complex.real_smul, ofReal_inv] using integral_comp_mul_left_Ioi f 0 ht
  change (t : ℂ)⁻¹ ^ (m + 1) * (∫ x in Ioi (0 : ℝ), f x) = _
  rw [pow_succ, mul_assoc, ← he, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
  have ht' : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
  simp only [f, ofReal_mul, inv_mul_cancel_left₀ ht', mul_pow, inv_pow]
  field_simp [ht']

private lemma mellin_log_integrable {F : ℝ → ℂ} (hF : Measurable F) {s : ℂ}
    (hi : MellinConvergent F s) :
    Integrable (fun u : ℝ => Real.exp (-s.re * u) • F (Real.exp (-u))) := by
  have h := ((integrable_comp_exp _).2 hi).comp_neg.norm
  have hm : Measurable (fun u : ℝ => Real.exp (-s.re * u) • F (Real.exp (-u))) := by fun_prop
  refine h.mono' hm.aestronglyMeasurable ?_
  refine .of_forall fun u => le_of_eq ?_
  change ‖Real.exp (-s.re * u) • F (Real.exp (-u))‖ =
    ‖Real.exp (-u) • ((Real.exp (-u) : ℂ) ^ (s - 1) • F (Real.exp (-u)))‖
  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    norm_cpow_eq_rpow_re_of_pos (Real.exp_pos _), sub_re, one_re,
    Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
  rw [← mul_assoc, ← Real.exp_add]
  congr 2
  ring

-- Away from the real axis we may use the reflected form of the kernel without exclusions.
private lemma weight_bound (m : ℕ) (z : ℂ) : ‖weight m z‖ ≤ (‖z‖ + m + 1) ^ m := by
  induction m with
  | zero => simp [weight]
  | succ m ih =>
    rw [weight, ascPochhammer_succ_eval, norm_mul, Nat.cast_succ, pow_succ]
    refine mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity)
    · exact ih.trans (pow_le_pow_left₀ (by positivity) (by linarith) _)
    · have h₁ := norm_add_le (z + 1) (m : ℂ)
      have h₂ := norm_add_le z (1 : ℂ)
      rw [Complex.norm_natCast] at h₁
      rw [norm_one] at h₂
      linarith

private lemma barnes_tail {φ : ℂ → ℂ} {m : ℕ} {b C P : ℝ}
    (hg : ∀ u v : ℝ, -b < u → ‖φ (Complex.mk u v)‖ ≤ C * Real.exp (P * |v|))
    {z : ℂ} (hre : -b < z.re) (him : 1 ≤ |z.im|) :
    ‖barnes φ m z‖ ≤ (4 * Real.pi * C) * (‖z‖ + m + 1) ^ m *
      Real.exp (-(Real.pi - P) * |z.im|) := by
  have hz (j : ℕ) : z + j + 1 ≠ 0 := by
    intro h
    have : z.im = 0 := by simpa using congrArg Complex.im h
    norm_num [this] at him
  have hg' := hg z.re z.im hre
  change ‖φ z‖ ≤ _ at hg'
  have hb := PeriodicEntire.norm_sin_pi_lower_bound z him
  have hs : 0 < ‖sin ((Real.pi : ℂ) * z)‖ := lt_of_lt_of_le (by positivity) hb
  have hi : Real.pi / ‖sin ((Real.pi : ℂ) * z)‖ ≤ 4 * Real.pi / Real.exp (Real.pi * |z.im|) := by
    rw [div_le_div_iff₀ hs (Real.exp_pos _)]
    nlinarith [mul_le_mul_of_nonneg_left hb Real.pi_pos.le]
  rw [barnes_eq_sin hz, norm_mul, norm_neg, norm_div,
    Complex.norm_of_nonneg Real.pi_pos.le, norm_mul]
  calc _ ≤ (4 * Real.pi / Real.exp (Real.pi * |z.im|)) *
          ((‖z‖ + m + 1) ^ m * (C * Real.exp (P * |z.im|))) := by
            exact mul_le_mul hi (mul_le_mul (weight_bound m z) hg' (norm_nonneg _) (by positivity))
              (by positivity) (by positivity)
       _ = _ := by
         rw [show -(Real.pi - P) * |z.im| = P * |z.im| - Real.pi * |z.im| by ring, Real.exp_sub]
         ring

-- Regular part of Γ(-z) at k. The recursion avoids division by a sine at an integer.
private noncomputable def regular : ℕ → ℂ → ℂ
  | 0, z => -Gamma (1 - z)
  | k + 1, z => regular k (z - 1) / (-z)

private def cell (k : ℕ) : Set ℂ := {z | z.re < k + 1 ∧ ∀ j : ℕ, j < k → (j : ℝ) < z.re}

private lemma cell_pred {k : ℕ} {z : ℂ} (hz : z ∈ cell (k + 1)) : z - 1 ∈ cell k := by
  obtain ⟨h₁, h₂⟩ := hz
  constructor
  · simp only [sub_re, one_re, Nat.cast_succ] at *; linarith
  · intro j hj
    have h := h₂ (j+1) (Nat.succ_lt_succ hj)
    simp only [sub_re, one_re, Nat.cast_succ] at *; linarith

private lemma regular_diff (k : ℕ) {z : ℂ} (hz : z ∈ cell k) :
    DifferentiableAt ℂ (regular k) z := by
  induction k generalizing z with
  | zero =>
    have h : 0 < (1 - z).re := by simpa using hz.1
    have hd : DifferentiableAt ℂ (fun w : ℂ => 1 - w) z := by fun_prop
    exact ((gamma_diff_pos h).comp z hd).neg
  | succ k ih =>
    have hp := hz.2 k k.lt_succ_self
    have hn : z ≠ 0 := by rintro rfl; simp at hp; linarith [k.cast_nonneg (α := ℝ)]
    exact ((ih (cell_pred hz)).comp z (differentiableAt_id.sub_const 1)).div differentiableAt_id.neg
      (neg_ne_zero.mpr hn)

private lemma regular_factor (k : ℕ) {z : ℂ} (hz : z ∈ cell k) :
    Gamma (-z) = regular k z / (z - k) := by
  induction k generalizing z with
  | zero =>
    by_cases hn : z = 0
    · simp [hn, regular]
    · rw [regular, Nat.cast_zero, sub_zero, show 1 - z = -z + 1 by ring,
        Gamma_add_one _ (neg_ne_zero.mpr hn)]
      field_simp
  | succ k ih =>
    have hp := hz.2 k k.lt_succ_self
    have hn : z ≠ 0 := by rintro rfl; simp at hp; linarith [k.cast_nonneg (α := ℝ)]
    have hg : Gamma (-z + 1) = -z * Gamma (-z) := Gamma_add_one _ (neg_ne_zero.mpr hn)
    have he := ih (cell_pred hz)
    rw [show -(z - 1) = -z + 1 by ring, hg] at he
    have he' := congrArg (fun x : ℂ => x / (-z)) he
    simp only [mul_div_cancel_left₀ _ (neg_ne_zero.mpr hn), div_div] at he'
    rw [he', regular, Nat.cast_succ, div_div,
      show (z - 1 - (k : ℂ)) * -z = -z * (z - (k + 1)) by ring]

private lemma regular_nat (k : ℕ) : regular k k = -((-1 : ℂ) ^ k) / k.factorial := by
  induction k with
  | zero => simp [regular]
  | succ k ih =>
    simp only [regular, Nat.cast_succ, add_sub_cancel_right, ih, pow_succ, Nat.factorial_succ,
      Nat.cast_mul, Nat.cast_succ]
    have hn : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
    have hs : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero k)
    field_simp [hn, hs]

private lemma rectangle_simple {a b c d : ℝ} {p : ℂ} (h₁ : a < p.re) (h₂ : p.re < b)
    (h₃ : c < p.im) (h₄ : p.im < d) {U : Set ℂ} (hU : IsOpen U) (hp : p ∈ U)
    (hR : (RectilinearRectangle.ofBounds a b c d).carrier ⊆ U)
    {A f : ℂ → ℂ} (hd : DifferentiableOn ℂ A U) (he : ∀ z ∈ U, f z = A z / (z - p)) :
    (RectilinearRectangle.ofBounds a b c d).boundaryIntegral f = 2 * Real.pi * I * A p := by
  let B := fun z : ℂ => (z-p) * A z
  have hB : DifferentiableOn ℂ B U := (differentiableOn_id.sub_const p).mul hd
  have hv : deriv B p = A p := by
    have hh :=
      ((hasDerivAt_id p).sub_const p).mul ((hd p hp).differentiableAt (hU.mem_nhds hp)).hasDerivAt
    simpa only [B, Pi.mul_def, id_eq, sub_self, zero_mul, one_mul, add_zero] using hh.deriv
  rw [← hv, ← RectilinearRectangle.boundaryIntegral_ofBounds_mul_inv_sub_sq h₁ h₂ h₃ h₄ hU hR hB]
  refine RectilinearRectangle.boundaryIntegral_congr_of_eqOn_carrier _ fun z hz => ?_
  rw [he z (hR hz)]
  by_cases hez : z = p
  · simp [hez, B]
  · dsimp [B]; field_simp [sub_ne_zero.mpr hez]

private lemma cell_open (k : ℕ) : IsOpen (cell k) := by
  have he : cell k = {z : ℂ | z.re < k + 1} ∩ ⋂ j ∈ Finset.range k, {z : ℂ | (j : ℝ) < z.re} := by
    ext; simp [cell]
  rw [he]
  exact (isOpen_lt continuous_re continuous_const).inter (isOpen_biInter_finset fun j _ =>
    isOpen_lt continuous_const continuous_re)

private lemma barnes_rectangle {φ : ℂ → ℂ} {b : ℝ} (hφ : AnalyticOn ℂ φ {z : ℂ | -b < z.re})
    (m k : ℕ) {a r V t : ℝ} (ha : -b < a) (ham : -(m + 1 : ℝ) < a)
    (hl : ∀ j : ℕ, j < k → (j : ℝ) < a) (hak : a < k) (hkr : (k : ℝ) < r)
    (hr : r < k + 1) (hV : 0 < V) (ht : 0 < t) :
    (RectilinearRectangle.ofBounds a r (-V) V).boundaryIntegral
      (fun z => barnes φ m z * (t : ℂ) ^ z) =
      2 * Real.pi * I * (-(φ k * weight m k * (-(t : ℂ)) ^ k)) := by
  let U := cell k ∩ {z : ℂ | -b < z.re} ∩ {z : ℂ | -(m+1 : ℝ) < z.re}
  let A := fun z : ℂ => regular k z * Gamma (z + m + 1) * φ z * (t : ℂ) ^ z
  have ho : IsOpen U := ((cell_open k).inter (isOpen_lt continuous_const continuous_re)).inter
    (isOpen_lt continuous_const continuous_re)
  have hkU : (k : ℂ) ∈ U := ⟨⟨⟨by simp, fun j hj => by simpa using (hl j hj).trans hak⟩,
    by simpa using ha.trans hak⟩, by simpa using ham.trans hak⟩
  have hR : (RectilinearRectangle.ofBounds a r (-V) V).carrier ⊆ U := by
    intro z hz
    rw [RectilinearRectangle.carrier, Complex.Rectangle, Complex.mem_reProdIm] at hz
    have hz' : z.re ∈ Icc a r := by simpa [uIcc_of_le (hak.trans hkr).le] using hz.1
    exact ⟨⟨⟨hz'.2.trans_lt hr, fun j hj => (hl j hj).trans_le hz'.1⟩, ha.trans_le hz'.1⟩,
      ham.trans_le hz'.1⟩
  have hd : DifferentiableOn ℂ A U := by
    intro z hz
    have hz' := hz.2
    change -(m+1 : ℝ) < z.re at hz'
    have h := gamma_diff_pos (z := z + m + 1) (by simp; linarith)
    have hφAt : DifferentiableWithinAt ℂ φ U z :=
      (hφ.differentiableOn.mono (show U ⊆ {z : ℂ | -b < z.re} from fun _ h => h.1.2)) z hz
    have hgAt : DifferentiableAt ℂ (fun z : ℂ => Gamma (z + m + 1)) z :=
      h.comp z ((differentiableAt_id.add_const _).add_const _)
    have htAt : DifferentiableAt ℂ (fun z : ℂ => (t : ℂ) ^ z) z := by
      apply DifferentiableAt.const_cpow differentiableAt_id
      exact Or.inl (ofReal_ne_zero.mpr ht.ne')
    exact (((regular_diff _ hz.1.1).mul hgAt).differentiableWithinAt.mul hφAt).mul
      htAt.differentiableWithinAt
  have hrect := rectangle_simple (p := (k : ℂ)) (by simpa using hak) (by simpa using hkr)
    (by simpa using neg_lt_zero.mpr hV) (by simpa using hV) ho hkU hR hd
    (f := fun z => barnes φ m z * (t : ℂ) ^ z) (fun z hz => by
      dsimp [A, barnes]; rw [regular_factor k hz.1.1]; ring)
  rw [hrect]
  congr 1
  simp only [A, regular_nat, cpow_natCast]
  rw [show (k : ℂ) + m + 1 = ((k+m : ℕ) : ℂ) + 1 by push_cast; ring, Gamma_nat_eq_factorial,
    ← weight_nat]
  have hn : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  rw [show (-(t : ℂ)) ^ k = (-1 : ℂ) ^ k * (t : ℂ) ^ k by rw [← mul_pow, neg_one_mul]]
  field_simp [hn]

private lemma vertical_jump {f : ℂ → ℂ} {a r : ℝ} {J : ℂ}
    (hrect : ∀ V : ℝ, 0 < V → (RectilinearRectangle.ofBounds a r (-V) V).boundaryIntegral f = J)
    (ha : Integrable (fun y : ℝ => f (a + y * I))) (hr : Integrable (fun y : ℝ => f (r + y * I)))
    (hlo : Tendsto (fun V : ℝ => ∫ x in a..r, f (x + ((-V : ℝ) : ℂ) * I)) atTop (𝓝 0))
    (hhi : Tendsto (fun V : ℝ => ∫ x in a..r, f (x + V * I)) atTop (𝓝 0)) :
    I * (∫ y : ℝ, f (r + y * I)) - I * (∫ y : ℝ, f (a + y * I)) = J := by
  have hr' := (intervalIntegral_tendsto_integral hr tendsto_neg_atTop_atBot tendsto_id).const_mul I
  have ha' := (intervalIntegral_tendsto_integral ha tendsto_neg_atTop_atBot tendsto_id).const_mul I
  have h := (((hlo.sub hhi).add hr').sub ha')
  simp only [sub_self, zero_add] at h
  apply tendsto_nhds_unique h
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with V hV
  simpa only [RectilinearRectangle.boundaryIntegral, RectilinearRectangle.ofBounds_first_re,
    RectilinearRectangle.ofBounds_second_re, RectilinearRectangle.ofBounds_first_im,
    RectilinearRectangle.ofBounds_second_im, smul_eq_mul, id_eq] using (hrect V hV).symm

private lemma horizontal_vanish {φ : ℂ → ℂ} {b C P t a r : ℝ} {m : ℕ} (hC : 0 < C)
    (hP : P < Real.pi) (hg : ∀ u v : ℝ, -b < u → ‖φ (Complex.mk u v)‖ ≤ C * Real.exp (P * |v|))
    (ha : -b < a) (har : a ≤ r) (ht : 0 < t) (ht' : t ≤ 1) {Y : ℝ → ℝ}
    (hY : ∀ V : ℝ, 0 ≤ V → |Y V| = V) :
    Tendsto (fun V : ℝ => ∫ x in a..r, barnes φ m (x + (Y V : ℂ) * I) *
      (t : ℂ) ^ ((x : ℂ) + (Y V : ℂ) * I)) atTop (𝓝 0) := by
  let K : ℝ := |a| + |r| + m + 2
  have hK : 0 ≤ K := by dsimp [K]; positivity
  let L := (4 * Real.pi * C) * K ^ m * t ^ a * |r-a|
  have htend :=
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (m : ℝ) _ (sub_pos.mpr hP)).const_mul L
  simp only [Real.rpow_natCast, mul_zero] at htend
  apply squeeze_zero_norm' _ htend
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with V hV
  have hy := hY V (by linarith)
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C :=
    (4 * Real.pi * C) * (K * V)^m * Real.exp (-(Real.pi-P)*V) * t ^ a)
    (fun x hx => ?_)).trans (le_of_eq ?_)
  · rw [uIoc_of_le har] at hx
    let z : ℂ := x + (Y V : ℂ) * I
    have hre : z.re = x := by simp [z]
    have him : |z.im| = V := by simpa [z] using hy
    have hw := barnes_tail (m := m) hg (z := z) (hre.symm ▸ ha.trans hx.1) (him.symm ▸ hV)
    rw [him] at hw
    have hn : ‖z‖ ≤ |x| + V := by
      simpa [z, norm_mul, Complex.norm_real, Real.norm_eq_abs, hy] using
        norm_add_le (x : ℂ) ((Y V : ℂ) * I)
    have hx' : |x| ≤ |a| + |r| := abs_le.mpr ⟨by linarith [hx.1, neg_abs_le a, abs_nonneg r],
      by linarith [hx.2, le_abs_self r, abs_nonneg a]⟩
    have hbnd : ‖z‖ + m + 1 ≤ K * V := by
      dsimp [K]
      nlinarith [mul_nonneg (show 0 ≤ |a| + |r| + (m:ℝ) + 1 by positivity) (sub_nonneg.mpr hV)]
    change ‖barnes φ m z * (t : ℂ) ^ z‖ ≤ _
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos ht, hre]
    have htbound := Real.rpow_le_rpow_of_exponent_ge ht ht' hx.1.le
    exact mul_le_mul (hw.trans (by gcongr)) htbound (Real.rpow_nonneg ht.le _) (by positivity)
  · dsimp [L]; rw [mul_pow]; ring

private lemma conclude_from_representation {F : ℝ → ℂ} {H : ℂ → ℂ} (m : ℕ) {s : ℂ}
    (hF : Measurable F) (hi : MellinConvergent F s) (hm : s.re < m + (1 : ℝ))
    (hrep : ∀ x : ℝ, 0 < x → smooth m F x = mellinInv s.re H x)
    (hH : Integrable (fun y : ℝ => H (s.re + 2 * (Real.pi : ℂ) * y * I)))
    (hc : Continuous (fun y : ℝ => H (s.re + 2 * (Real.pi : ℂ) * y * I)))
    (A : ℂ) (hval : H s = Gamma (m+1-s) * A) : mellin F s = A := by
  have hsm := smooth_mellin m hF hi hm
  have hmeas : Measurable (smooth m F) := by
    have hj : Measurable (fun p : ℝ × ℝ => (p.2 : ℂ) ^ m * cexp (-(p.2 : ℂ)) * F (p.1 * p.2)) := by
      fun_prop
    exact (hj.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioi 0))).measurable
  have he := reverse_mellin hrep (mellin_log_integrable hmeas hsm.1) hH hc
  rw [hsm.2, hval] at he
  exact mul_left_cancel₀ (Gamma_ne_zero_of_re_pos (by simpa using sub_pos.mpr hm)) he

private noncomputable def lineValue (φ : ℂ → ℂ) (m : ℕ) (t x : ℝ) : ℂ :=
  (2 * (Real.pi : ℂ))⁻¹ * ∫ y : ℝ, barnes φ m (x + y * I) * (t : ℂ) ^ ((x : ℂ) + y * I)

private lemma one_shift {φ : ℂ → ℂ} {b C P t a r : ℝ} (hφ : AnalyticOn ℂ φ {z : ℂ | -b < z.re})
    (m k : ℕ) (hC : 0 < C) (hP : P < Real.pi)
    (hg : ∀ u v : ℝ, -b < u → ‖φ (Complex.mk u v)‖ ≤ C * Real.exp (P * |v|))
    (ha : -b < a) (ham : -(m + 1 : ℝ) < a) (hl : ∀ j : ℕ, j < k → (j : ℝ) < a)
    (hak : a < k) (hkr : (k : ℝ) < r) (hr : r < k + 1) (ht : 0 < t) (ht' : t ≤ 1)
    (hA : Integrable (fun y : ℝ => barnes φ m (a + y * I) * (t : ℂ) ^ ((a : ℂ) + y * I)))
    (hR : Integrable (fun y : ℝ => barnes φ m (r + y * I) * (t : ℂ) ^ ((r : ℂ) + y * I))) :
    lineValue φ m t a - lineValue φ m t r = φ k * weight m k * (-(t : ℂ)) ^ k := by
  let f := fun z : ℂ => barnes φ m z * (t : ℂ) ^ z
  have hj := vertical_jump (f := f)
    (fun _ hV => barnes_rectangle hφ m k ha ham hl hak hkr hr hV ht) hA hR
    (horizontal_vanish (m := m) hC hP hg ha (hak.trans hkr).le ht ht'
      (Y := fun V => -V) fun _ h => (abs_neg _).trans (abs_of_nonneg h))
    (horizontal_vanish (m := m) hC hP hg ha (hak.trans hkr).le ht ht'
      (Y := id) fun _ h => abs_of_nonneg h)
  have e : (∫ y : ℝ, f (a + y * I)) - (∫ y : ℝ, f (r + y * I)) =
      (2 * (Real.pi : ℂ)) * (φ k * weight m k * (-(t : ℂ)) ^ k) := by
    apply mul_left_cancel₀ I_ne_zero
    linear_combination -hj
  change (2 * (Real.pi : ℂ))⁻¹ * (∫ y : ℝ, f (a + y * I)) -
    (2 * (Real.pi : ℂ))⁻¹ * (∫ y : ℝ, f (r + y * I)) = _
  rw [← mul_sub, e,
    inv_mul_cancel_left₀ (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero))]

private lemma sum_shifts {φ : ℂ → ℂ} {b C P t c : ℝ} (hφ : AnalyticOn ℂ φ {z : ℂ | -b < z.re})
    (m : ℕ) (hC : 0 < C) (hP : P < Real.pi)
    (hg : ∀ u v : ℝ, -b < u → ‖φ (Complex.mk u v)‖ ≤ C * Real.exp (P * |v|))
    (hc : -b < c) (hcm : -(m + 1 : ℝ) < c) (hc₀ : c < 0) (ht : 0 < t) (ht' : t ≤ 1)
    (hA : Integrable (fun y : ℝ => barnes φ m (c + y * I) * (t : ℂ) ^ ((c : ℂ) + y * I)))
    (hR : ∀ n : ℕ, let r : ℝ := n + 1/2
      Integrable (fun y : ℝ => barnes φ m (r + y * I) * (t : ℂ) ^ ((r : ℂ) + y * I))) (n : ℕ) :
    lineValue φ m t c - lineValue φ m t (n + 1/2) =
      ∑ k ∈ Finset.range (n+1), φ k * weight m k * (-(t : ℂ)) ^ k := by
  induction n with
  | zero =>
    simpa using one_shift hφ m 0 hC hP hg hc hcm (by simp) (by simpa using hc₀)
      (by norm_num : ((0 : ℕ) : ℝ) < (0 : ℕ) + (1/2 : ℝ)) (by norm_num) ht ht' hA (hR 0)
  | succ n ih =>
    have hn := n.cast_nonneg (α := ℝ)
    have hj := one_shift hφ m (n+1) hC hP hg (a := n+1/2) (r := (↑(n+1 : ℕ) : ℝ) + 1/2)
      (by linarith) (by linarith) (fun j hj => by
        have h : (j : ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ hj
        linarith) (by push_cast; linarith) (by linarith) (by linarith) ht ht' (hR n) (hR (n+1))
    rw [Finset.sum_range_succ]
    linear_combination ih + hj

private lemma half_line_sine (n : ℕ) (v : ℝ) :
    ‖sin ((Real.pi : ℂ) * (n + 1 / 2 + v * I))‖ = Real.cosh (Real.pi * v) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, zero_add, show (Real.pi : ℂ) * (1 / 2 + v * I) =
      Real.pi / 2 + ((Real.pi * v : ℝ) : ℂ) * I by push_cast; ring,
      sin_add, sin_pi_div_two, cos_pi_div_two, cos_mul_I, ← ofReal_cosh]
    simp only [one_mul, zero_mul, add_zero, Complex.norm_of_nonneg (Real.cosh_pos _).le]
  | succ n ih =>
    rw [Nat.cast_succ, show (Real.pi : ℂ) * ((n + 1) + 1 / 2 + v * I) =
      Real.pi * (n + 1 / 2 + v * I) + Real.pi by ring, sin_add_pi, norm_neg, ih]

private lemma exp_abs_integrable {d : ℝ} (hd : 0 < d) :
    Integrable (fun y : ℝ => Real.exp (-d * |y|)) := by
  apply Integrable.of_integral_ne_zero
  rw [integral_comp_abs (f := fun x => Real.exp (-d * x)),
    integral_exp_mul_Ioi (neg_lt_zero.mpr hd)]
  simp [hd.ne']

private lemma right_edge_bound {φ : ℂ → ℂ} (m : ℕ) {b C P t : ℝ} (hb : 0 < b) (hC : 0 < C)
    (hP : P < Real.pi) (hg : ∀ u v : ℝ, -b < u → ‖φ (Complex.mk u v)‖ ≤ C * Real.exp (P * |v|))
    (ht : 0 < t) (ht₁ : t < 1) : ∃ D d : ℝ, 0 < d ∧ ∀ (n : ℕ) (v : ℝ),
      let z : ℂ := n + 1 / 2 + v * I
      ‖barnes φ m z * (t : ℂ) ^ z‖ ≤ (D * Real.exp (-d * n)) * Real.exp (-d * |v|) := by
  let d := min (-Real.log t) (Real.pi - P) / 2
  have hl := Real.log_neg ht ht₁
  have hd : 0 < d := half_pos (lt_min (by linarith) (by linarith))
  have hd₁ : 2 * d ≤ -Real.log t := by dsimp [d]; linarith [min_le_left (-Real.log t) (Real.pi-P)]
  have hd₂ : 2 * d ≤ Real.pi - P := by dsimp [d]; linarith [min_le_right (-Real.log t) (Real.pi-P)]
  obtain ⟨K, hK⟩ := pow_exp_bound (r := (m : ℝ)) m.cast_nonneg hd
  refine ⟨(2 * Real.pi * C) * (K * Real.exp (d * (m + 2))), d, hd, ?_⟩
  intro n v z
  let X : ℝ := n + |v| + (m + 2)
  have hn := n.cast_nonneg (α := ℝ)
  have hX : 0 < X := by dsimp [X]; positivity
  have hp := hK X hX
  rw [Real.rpow_natCast] at hp
  have hre : z.re = n + 1 / 2 := by simp [z]
  have him : z.im = v := by simp [z]
  have hπ := Real.pi_pos
  have hs : Real.exp (Real.pi * |v|) / 2 ≤ ‖sin ((Real.pi : ℂ) * z)‖ := by
    rw [half_line_sine, ← Real.cosh_abs, abs_mul, abs_of_pos hπ, Real.cosh_eq]
    linarith [Real.exp_pos (-(Real.pi * |v|))]
  have hsz : 0 < ‖sin ((Real.pi : ℂ) * z)‖ := lt_of_lt_of_le (by positivity) hs
  have hs' : Real.pi / ‖sin ((Real.pi : ℂ) * z)‖ ≤ 2 * Real.pi / Real.exp (Real.pi * |v|) := by
    rw [div_le_div_iff₀ hsz (Real.exp_pos _)]; nlinarith [mul_le_mul_of_nonneg_left hs hπ.le]
  have hw : ‖weight m z‖ ≤ X ^ m := by
    apply (weight_bound m z).trans
    apply pow_le_pow_left₀ (by positivity)
    have H := norm_add_le ((n : ℂ) + 1 / 2) ((v : ℂ) * I)
    have H' := norm_add_le (n : ℂ) (1 / 2)
    simp at H H'
    dsimp [z, X]; linarith
  have hG := hg z.re z.im (by rw [hre]; linarith)
  change ‖φ z‖ ≤ _ at hG
  rw [him] at hG
  have hnz (j : ℕ) : z + j + 1 ≠ 0 := by
    intro e; have he := congrArg Complex.re e; simp [hre] at he; linarith [j.cast_nonneg (α := ℝ)]
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos ht, hre, barnes_eq_sin hnz, norm_mul, norm_neg,
    norm_div, Complex.norm_of_nonneg hπ.le, norm_mul, Real.rpow_def_of_pos ht]
  calc _ ≤ (2 * Real.pi / Real.exp (Real.pi * |v|)) * (X ^ m * (C * Real.exp (P * |v|))) *
          Real.exp (Real.log t * (n + 1/2)) := by
            apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
            exact mul_le_mul hs' (mul_le_mul hw hG (norm_nonneg _) (by positivity))
              (by positivity) (by positivity)
       _ = (2 * Real.pi * C) * (X ^ m * Real.exp (-d * X)) *
          Real.exp (Real.log t * (n+1/2) - (Real.pi-P)*|v| + d*X) := by
            rw [show Real.log t * (n+1/2) - (Real.pi-P)*|v| + d*X =
                Real.log t * (n+1/2) + P*|v| - Real.pi*|v| + d*X by ring,
              Real.exp_add, Real.exp_sub, Real.exp_add, neg_mul, Real.exp_neg]
            field_simp
       _ ≤ (2 * Real.pi * C) * K * Real.exp (d * (m+2) - d*n - d*|v|) := by
            have hKn : 0 ≤ K := le_trans (by positivity) hp
            gcongr
            dsimp [X]
            nlinarith [mul_le_mul_of_nonneg_right hd₁ hn,
              mul_le_mul_of_nonneg_right hd₂ (abs_nonneg v)]
       _ = _ := by rw [Real.exp_sub, Real.exp_sub]; simp only [neg_mul, Real.exp_neg]; ring

private lemma right_edge_vanish {φ : ℂ → ℂ} (m : ℕ) {b C P t : ℝ} (hb : 0 < b) (hC : 0 < C)
    (hP : P < Real.pi) (hg : ∀ u v : ℝ, -b < u → ‖φ (Complex.mk u v)‖ ≤ C * Real.exp (P * |v|))
    (ht : 0 < t) (ht₁ : t < 1) :
    Tendsto (fun n : ℕ => lineValue φ m t (n+1/2)) atTop (𝓝 0) := by
  obtain ⟨D,d,hd,h⟩ := right_edge_bound m hb hC hP hg ht ht₁
  have hlim : Tendsto (fun n : ℕ => Real.exp (-d * n)) atTop (𝓝 0) := by
    have htend : Tendsto (fun u : ℝ => Real.exp (-d * u)) atTop (𝓝 0) := by
      simpa only [Real.rpow_zero, one_mul] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 d hd
    exact (htend.comp (tendsto_natCast_atTop_atTop (R := ℝ))).congr fun _ => rfl
  have hnorm (n : ℕ) : ∀ y : ℝ,
      ‖barnes φ m ((↑((n : ℝ) + 1/2) : ℂ) + y * I) * (t : ℂ) ^ ((↑((n : ℝ) + 1/2) : ℂ) + y * I)‖ ≤
        D * Real.exp (-d * n) * Real.exp (-d * |y|) := by
    intro y
    simpa using h n y
  apply squeeze_zero_norm' _ (show Tendsto (fun n : ℕ => ‖(2 * (Real.pi : ℂ))⁻¹‖ *
    (D * Real.exp (-d * n) * ∫ y : ℝ, Real.exp (-d * |y|))) atTop (𝓝 0) by
    simpa using
      ((hlim.const_mul D).mul_const (∫ y : ℝ, Real.exp (-d * |y|))).const_mul
        ‖(2 * (Real.pi : ℂ))⁻¹‖)
  refine .of_forall fun n => ?_
  rw [lineValue, norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [← integral_const_mul]
  exact norm_integral_le_of_norm_le ((exp_abs_integrable hd).const_mul _) (.of_forall (hnorm n))

private lemma small_argument {φ : ℂ → ℂ} {F : ℝ → ℂ} {b C P t c : ℝ} (m : ℕ)
    (hφ : AnalyticOn ℂ φ {z : ℂ | -b < z.re}) (hC : 0 < C) (hP : P < Real.pi)
    (hg : ∀ u v : ℝ, -b < u → ‖φ (Complex.mk u v)‖ ≤ C * Real.exp (P * |v|))
    (hc : -b < c) (hcm : -(m + 1 : ℝ) < c) (hc₀ : c < 0) (ht : 0 < t) (ht₁ : t < 1)
    (hF : ∀ x : ℝ, 0 < x → HasSum (fun k : ℕ => φ k * (-(x : ℂ)) ^ k / k.factorial) (F x))
    (hA : Integrable (fun y : ℝ => barnes φ m (c + y * I) * (t : ℂ) ^ ((c : ℂ) + y * I)))
    (hR : ∀ n : ℕ, let r : ℝ := n + 1/2
      Integrable (fun y : ℝ => barnes φ m (r + y * I) * (t : ℂ) ^ ((r : ℂ) + y * I))) :
    lineValue φ m t c = smooth m F t := by
  have hb : 0 < b := by linarith
  have he := sum_shifts hφ m hC hP hg hc hcm hc₀ ht ht₁.le hA hR
  have hl := (tendsto_const_nhds (x := lineValue φ m t c)).sub
    (right_edge_vanish m hb hC hP hg ht ht₁)
  simp only [sub_zero] at hl
  have hs := (smoothed_series m (coefficient_bound hb hg) ht ht₁ hF).tendsto_sum_nat
  have hsucc : Tendsto Nat.succ atTop atTop := tendsto_atTop_mono (fun n => n.le_succ) tendsto_id
  exact tendsto_nhds_unique (hl.congr he) (hs.comp hsucc)

private lemma lineValue_eq_inverse (φ : ℂ → ℂ) (m : ℕ) (σ t : ℝ) :
    lineValue φ m t (-σ) = mellinInv σ (fun z => barnes φ m (-z)) t := by
  let g := fun v : ℝ => (t : ℂ) ^ (-((σ : ℂ) + v * I)) * barnes φ m (-((σ : ℂ) + v * I))
  have hg := integral_neg_eq_self g
  change _ = ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ y : ℝ, g y
  rw [← hg, lineValue]
  push_cast
  rw [one_div]
  congr 1
  apply integral_congr_ae
  filter_upwards with v
  dsimp [g]
  push_cast
  rw [show -((σ : ℂ) + -(v : ℂ) * I) = -(σ : ℂ) + v * I by ring, mul_comm]

private noncomputable def onLine (φ : ℂ → ℂ) (m : ℕ) (c v : ℝ) : ℂ :=
  barnes φ m (c + v * I)

private lemma onLine_continuous {φ : ℂ → ℂ} {m : ℕ} {b c : ℝ}
    (hm : b ≤ m + (1 : ℝ)) (hc : -b < c) (hc₀ : c < 0)
    (hφ : AnalyticOn ℂ φ {z : ℂ | -b < z.re}) : Continuous (onLine φ m c) := by
  have hz : Continuous (fun v : ℝ => (c : ℂ) + v * I) := by fun_prop
  exact (barnes_analytic hm hφ).continuousOn.comp_continuous hz fun v => by
    change -b < ((c : ℂ) + v * I).re ∧ ((c : ℂ) + v * I).re < 0
    simpa using And.intro hc hc₀

-- The exponential margin in the reflection formula absorbs the polynomial weight.
private lemma onLine_decay {φ : ℂ → ℂ} {b C P c : ℝ} {m : ℕ} (hc : -b < c)
    (hC : 0 < C) (hP : P < Real.pi)
    (hg : ∀ u v : ℝ, -b < u → ‖φ (Complex.mk u v)‖ ≤ C * Real.exp (P * |v|))
    (hk : Continuous (onLine φ m c)) :
    ∃ D d : ℝ, 0 < d ∧ ∀ v, ‖onLine φ m c v‖ ≤ D * Real.exp (-d * |v|) := by
  let d := (Real.pi - P) / 2
  have hd : 0 < d := half_pos (sub_pos.mpr hP)
  let A : ℝ := |c| + m + 1
  have hA : 0 < A := by dsimp [A]; positivity
  have hf : Continuous (fun v : ℝ => ‖onLine φ m c v‖ * Real.exp (d * |v|)) := by fun_prop
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-1 : ℝ) 1) hf.continuousOn
  obtain ⟨K, hK⟩ := pow_exp_bound (r := (m : ℝ)) m.cast_nonneg hd
  refine ⟨max B (4 * Real.pi * C * K * Real.exp (d * A)), d, hd, fun v => ?_⟩
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  by_cases hv : |v| < 1
  · exact (le_abs_self _).trans ((hB v (abs_le.mp hv.le)).trans (le_max_left _ _))
  · have hv' := not_lt.mp hv
    let z : ℂ := c + v * I
    have hl := barnes_tail (m := m) hg (z := z) (by simpa [z] using hc) (by simpa [z] using hv')
    have hn : ‖z‖ ≤ |c| + |v| := by
      simpa [z, Complex.norm_real, Real.norm_eq_abs] using norm_add_le (c : ℂ) ((v : ℂ) * I)
    have hq : ‖z‖ + m + 1 ≤ A + |v| := by dsimp [A]; linarith
    rw [show z.im = v by simp [z]] at hl
    have hp := hK (A + |v|) (by positivity)
    rw [Real.rpow_natCast] at hp
    change ‖barnes φ m z‖ * _ ≤ _
    apply le_trans _ (le_max_right _ _)
    calc ‖barnes φ m z‖ * Real.exp (d * |v|) ≤
          (4 * Real.pi * C) * (A + |v|) ^ m * Real.exp (-(Real.pi-P)*|v|) * Real.exp (d*|v|) := by
            apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
            apply hl.trans
            gcongr
         _ = (4 * Real.pi * C) * ((A + |v|)^m * Real.exp (-d*(A+|v|))) * Real.exp (d*A) := by
            have he : -(Real.pi-P)*|v| + d*|v| = -d*(A+|v|) + d*A := by dsimp [d]; ring
            simp only [mul_assoc, ← Real.exp_add, he]
         _ ≤ _ := by gcongr

private lemma right_line_integrable {φ : ℂ → ℂ} {b C P t : ℝ} (m n : ℕ) (hb : 0 < b)
    (hφ : AnalyticOn ℂ φ {z : ℂ | -b < z.re}) (hC : 0 < C) (hP : P < Real.pi)
    (hg : ∀ u v : ℝ, -b < u → ‖φ (Complex.mk u v)‖ ≤ C * Real.exp (P * |v|))
    (ht : 0 < t) (ht' : t < 1) :
    let r : ℝ := n + 1/2
    Integrable (fun y : ℝ => barnes φ m (r + y * I) * (t : ℂ) ^ ((r : ℂ) + y * I)) := by
  intro r
  let z := fun v : ℝ => (r : ℂ) + v * I
  have hn := n.cast_nonneg (α := ℝ)
  have hz : Continuous z := by dsimp [z]; fun_prop
  have hf : Continuous (fun v => φ (z v)) := hφ.continuousOn.comp_continuous hz fun v => by
    change -b < (z v).re
    simp [z, r]; linarith
  have hw : Continuous (fun v => weight m (z v)) :=
    (ascPochhammer ℂ m).continuous.comp (hz.add continuous_const)
  have he (v : ℝ) := barnes_eq_sin (φ := φ) (m := m) (z := z v) (fun j e => by
    have hj := congrArg Complex.re e
    simp [z, r] at hj
    linarith [j.cast_nonneg (α := ℝ)])
  obtain ⟨D,d,hd,h⟩ := right_edge_bound m hb hC hP hg ht ht'
  refine ((exp_abs_integrable hd).const_mul (D * Real.exp (-d * n))).mono' ?_
    (.of_forall fun v => ?_)
  · change AEStronglyMeasurable (fun v => barnes φ m (z v) * (t : ℂ) ^ z v) _
    simp_rw [he]
    have hsine : Continuous (fun v => sin ((Real.pi : ℂ) * z v)) := by fun_prop
    have hquot : Measurable (fun v => -((Real.pi : ℂ) / sin (Real.pi * z v))) :=
      (measurable_const.div hsine.measurable).neg
    have hpow : Continuous (fun v => (t : ℂ) ^ z v) := by
      simp_rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr ht.ne')]
      fun_prop
    exact ((hquot.mul (hw.measurable.mul hf.measurable)).mul hpow.measurable).aestronglyMeasurable
  · simpa [r] using h n v

private lemma left_line_integrable {k : ℝ → ℂ} {D d c t : ℝ} (hk : Continuous k)
    (hd : 0 < d) (h : ∀ v, ‖k v‖ ≤ D * Real.exp (-d * |v|)) (ht : 0 < t) :
    Integrable (fun v : ℝ => k v * (t : ℂ) ^ ((c : ℂ) + v * I)) := by
  refine (((exp_abs_integrable hd).const_mul D).mul_const (t ^ c)).mono'
    (by apply Measurable.aestronglyMeasurable; fun_prop) (.of_forall fun v => ?_)
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos ht]
  simpa using mul_le_mul_of_nonneg_right (h v) (Real.rpow_nonneg ht.le c)

private noncomputable def oscillatory (k : ℝ → ℂ) (z : ℂ) : ℂ :=
  ∫ v : ℝ, cexp (z * (v * I)) * k v

-- Exponential decay of the vertical kernel makes its Fourier transform analytic
-- in a horizontal strip, not merely continuous on the real axis.
private lemma oscillatory_analytic {k : ℝ → ℂ} {D d : ℝ} (hk : Continuous k) (hd : 0 < d)
    (h : ∀ v, ‖k v‖ ≤ D * Real.exp (-d * |v|)) :
    AnalyticOnNhd ℂ (oscillatory k) {z : ℂ | |z.im| < d / 2} := by
  let U := {z : ℂ | |z.im| < d / 2}
  have ho : IsOpen U := isOpen_lt continuous_im.abs continuous_const
  apply DifferentiableOn.analyticOnNhd _ ho
  intro z hz
  let A := fun (w : ℂ) (v : ℝ) => cexp (w * (v * I)) * k v
  let B := fun (w : ℂ) (v : ℝ) => ((v : ℂ) * I) * A w v
  have hD : 0 ≤ D := by simpa using (norm_nonneg _).trans (h 0)
  have hA (w : ℂ) : Continuous (A w) := by dsimp [A]; fun_prop
  have hbnd (w : ℂ) (hw : w ∈ U) (v : ℝ) : ‖A w v‖ ≤ D * Real.exp (-(d/2)*|v|) := by
    change |w.im| < d/2 at hw
    have hle : -(w.im * v) ≤ d/2 * |v| := calc
      -(w.im * v) ≤ |w.im * v| := neg_le_abs _
      _ ≤ d/2 * |v| := by rw [abs_mul]; gcongr
    dsimp [A]
    rw [norm_mul, norm_exp, show (w * (v * I)).re = -(w.im*v) by simp [mul_re]]
    calc _ ≤ Real.exp (d/2 * |v|) * (D * Real.exp (-d * |v|)) :=
           mul_le_mul (Real.exp_le_exp.mpr hle) (h v) (norm_nonneg _) (Real.exp_pos _).le
         _ = _ := by rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
  have hi := ((exp_abs_integrable (half_pos hd)).const_mul D).mono' (hA z).aestronglyMeasurable
    (.of_forall (hbnd z hz))
  obtain ⟨K,hK⟩ := pow_exp_bound (r := 1) zero_le_one (show 0 < d/4 by linarith)
  have hK' (v : ℝ) : |v| * Real.exp (-(d/4)*|v|) ≤ K := by
    rcases eq_or_ne v 0 with rfl | hv
    · have hle : Real.exp (-(d/4)) ≤ K := by simpa using hK 1 one_pos
      simpa using (Real.exp_pos _).le.trans hle
    · simpa using hK |v| (abs_pos.mpr hv)
  have hdom (v : ℝ) (w : ℂ) (hw : w ∈ U) : ‖B w v‖ ≤ D*K * Real.exp (-(d/4)*|v|) := by
    simp only [B, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_I, mul_one]
    calc |v| * ‖A w v‖ ≤ |v| * (D * Real.exp (-(d/2)*|v|)) := by gcongr; exact hbnd w hw v
         _ = D * (|v| * Real.exp (-(d/4)*|v|)) * Real.exp (-(d/4)*|v|) := by
            rw [show -(d/2)*|v| = -(d/4)*|v| + -(d/4)*|v| by ring, Real.exp_add]; ring
         _ ≤ _ := by gcongr; exact hK' v
  have hder (v : ℝ) (w : ℂ) : HasDerivAt (fun w => A w v) (B w v) w := by
    have hh := ((((hasDerivAt_id w).mul_const ((v : ℂ)*I)).cexp).mul_const (k v))
    convert hh using 1 <;> dsimp [B, A]; ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := A) (F' := B) (μ := volume)
    (ho.mem_nhds hz) (.of_forall fun w => (hA w).aestronglyMeasurable) hi
    ((show Continuous (B z) by dsimp [B]; fun_prop).aestronglyMeasurable)
    (.of_forall hdom) ((exp_abs_integrable (show 0 < d/4 by linarith)).const_mul (D*K))
    (.of_forall fun v w _ => hder v w)).2.differentiableAt.differentiableWithinAt

private lemma lineValue_exp (φ : ℂ → ℂ) (m : ℕ) (c y : ℝ) :
    lineValue φ m (Real.exp y) c = (2 * (Real.pi : ℂ))⁻¹ *
      (cexp ((y : ℂ) * c) * oscillatory (onLine φ m c) y) := by
  rw [lineValue, oscillatory]
  congr 1
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with v
  rw [MellinInversePowerOfLinear.ofReal_exp_cpow, mul_add, Complex.exp_add]
  unfold onLine
  ring

private lemma all_arguments {φ : ℂ → ℂ} {F : ℝ → ℂ} {m : ℕ} {c d D : ℝ} {s : ℂ}
    (hi : MellinConvergent F s) (hm : s.re < m + (1 : ℝ))
    (hk : Continuous (onLine φ m c)) (hd : 0 < d)
    (h : ∀ v, ‖onLine φ m c v‖ ≤ D * Real.exp (-d * |v|))
    (hsmall : ∀ t : ℝ, 0 < t → t < 1 → lineValue φ m t c = smooth m F t) :
    ∀ t : ℝ, 0 < t → lineValue φ m t c = smooth m F t := by
  let L := fun y : ℝ => (2 * (Real.pi : ℂ))⁻¹ *
    (cexp ((y : ℂ) * c) * oscillatory (onLine φ m c) y)
  let R := fun y : ℝ => laplaceSmooth m F (cexp (-(y : ℂ)))
  have hL : AnalyticOnNhd ℝ L univ := by
    intro y _
    have hos := oscillatory_analytic hk hd h (y : ℂ) (by simpa using half_pos hd)
    have hos' : AnalyticAt ℝ (fun x : ℝ => oscillatory (onLine φ m c) x) y :=
      (hos.restrictScalars (𝕜 := ℝ)).comp (ofRealCLM.analyticAt y)
    have hexp : AnalyticAt ℝ (fun x : ℝ => cexp ((x : ℂ) * c)) y := by
      have he : AnalyticAt ℂ (fun x : ℂ => cexp (x * c)) (y : ℂ) := by fun_prop
      exact (he.restrictScalars (𝕜 := ℝ)).comp (ofRealCLM.analyticAt y)
    exact analyticAt_const.mul (hexp.mul hos')
  have hR : AnalyticOnNhd ℝ R univ := by
    intro y _
    have hp : 0 < (cexp (-(y : ℂ))).re := by simpa [Complex.exp_re] using Real.exp_pos (-y)
    have hr := laplaceSmooth_analytic m hi hm _ hp
    have he : AnalyticAt ℂ (fun x : ℂ => cexp (-x)) (y : ℂ) := by fun_prop
    have hcplx := hr.comp (f := fun x : ℂ => cexp (-x)) he
    exact (hcplx.restrictScalars (𝕜 := ℝ)).comp (ofRealCLM.analyticAt y)
  have hR' (y : ℝ) : R y = smooth m F (Real.exp y) := by
    simpa only [R, Complex.exp_neg, ← Complex.ofReal_exp] using
      laplaceSmooth_inv (F := F) m (Real.exp_pos y)
  have he : L = R := hL.eq_of_eventuallyEq hR (z₀ := -1) (by
    filter_upwards [gt_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with y hy
    rw [hR', ← hsmall _ (Real.exp_pos _) (Real.exp_lt_one_iff.mpr hy), lineValue_exp])
  intro t ht
  have ht' := congrFun he (Real.log t)
  dsimp only [L] at ht'
  rw [hR', ← lineValue_exp, Real.exp_log ht] at ht'
  exact ht'

private lemma master_measurable {φ : ℂ → ℂ} {F : ℝ → ℂ} {b : ℝ} {s : ℂ}
    (hb : 0 < b) (hs : 0 < s.re) (hs' : s.re < b) (hφ : AnalyticOn ℂ φ {z : ℂ | -b < z.re})
    (hgrowth : ∃ C : ℝ, 0 < C ∧ ∃ P : ℝ, P < Real.pi ∧
      ∀ u v : ℝ, -b < u → ‖φ (Complex.mk u v)‖ ≤ C * Real.exp (P * |v|))
    (hf : Measurable F)
    (hF : ∀ x : ℝ, 0 < x → HasSum (fun k : ℕ => φ k * (-(x : ℂ)) ^ k / k.factorial) (F x))
    (hi : MellinConvergent F s) : mellin F s = Gamma s * φ (-s) := by
  obtain ⟨C,hC,P,hP,hg⟩ := hgrowth
  obtain ⟨m, hm⟩ := exists_nat_ge b
  let c := -s.re
  have hmc : b ≤ m + (1 : ℝ) := by linarith
  have hcm : -(m + (1 : ℝ)) < c := by dsimp [c]; linarith
  have hc : -b < c := neg_lt_neg hs'
  have hc₀ : c < 0 := neg_lt_zero.mpr hs
  have hk := onLine_continuous (m := m) hmc hc hc₀ hφ
  obtain ⟨D,d,hd,h⟩ := onLine_decay hc hC hP hg hk
  have hsm (t : ℝ) (ht : 0 < t) (ht' : t < 1) := small_argument m hφ hC hP hg hc hcm hc₀ ht ht' hF
    (left_line_integrable hk hd h ht) (fun n => right_line_integrable m n hb hφ hC hP hg ht ht')
  have hall := all_arguments hi (hs'.trans_le hmc) hk hd h hsm
  let H := fun z => barnes φ m (-z)
  have he (v : ℝ) : H (s.re + 2 * (Real.pi : ℂ) * v * I) = onLine φ m c (-(2*Real.pi)*v) := by
    unfold H onLine c
    congr 1
    push_cast; ring
  have hi' := ((exp_abs_integrable hd).const_mul D).mono' hk.aestronglyMeasurable (.of_forall h)
  refine conclude_from_representation (H := H) m hf hi (hs'.trans_le hmc)
    (fun t ht => (hall t ht).symm.trans (lineValue_eq_inverse φ m s.re t)) ?_ ?_ _ ?_
  · simp_rw [he]
    exact hi'.comp_mul_left' (neg_ne_zero.mpr (mul_ne_zero two_ne_zero Real.pi_ne_zero))
  · simp_rw [he]
    exact hk.comp (by fun_prop)
  · simp only [H, barnes, neg_neg]
    rw [show -s + (m : ℂ) + 1 = m + 1 - s by ring]; ring

@[expose] public section

/-- **Ramanujan's master theorem.** Let $a$ and $b$ be real numbers with $0 < a < b$, and let
$s$ be a complex number with $a < \operatorname{Re} s < b$. Let $\varphi$ be a function from
$\mathbb{C}$ to $\mathbb{C}$ that is analytic on the half-plane $\operatorname{Re} z > -b$, and
suppose there are real constants $C > 0$ and $P < \pi$ such that
$|\varphi(u + iv)| \le C e^{P|v|}$ for all real $u$ and $v$ with $u > -b$. Let $F$ be a function
from $\mathbb{R}$ to $\mathbb{C}$ such that for every real $x > 0$ the series
$\sum_{k=0}^{\infty} \varphi(k)\,(-x)^k / k!$ converges unconditionally to $F(x)$, and suppose
that $x \mapsto x^{s-1} F(x)$ is Lebesgue integrable on $(0, \infty)$, where
$x^{s-1} = e^{(s-1)\log x}$. Then

$$\int_0^\infty x^{s-1} F(x)\,dx = \Gamma(s)\,\varphi(-s).$$

This is a specialization of the theorem: the growth bound on $\varphi$ is uniform in
$\operatorname{Re} z$, and integrability of $x^{s-1} F(x)$ is assumed rather than derived.

Source: https://en.wikipedia.org/wiki/Ramanujan%27s_master_theorem
(Raw: `int_0^infty x^{s-1} sum_k phi(k)(-x)^k/k! dx = Gamma(s) phi(-s)`.) -/
theorem Ramanujan_master_theorem
    (φ : ℂ → ℂ) (F : ℝ → ℂ) (a b : ℝ) (s : ℂ)
    (ha : 0 < a) (hab : a < b)
    (hs : a < s.re ∧ s.re < b)
    (hφ : AnalyticOn ℂ φ {z : ℂ | -b < z.re})
    (hgrowth : ∃ C : ℝ, 0 < C ∧ ∃ P : ℝ, P < Real.pi ∧
      ∀ u v : ℝ, -b < u → ‖φ (Complex.mk u v)‖ ≤ C * Real.exp (P * |v|))
    (hF : ∀ x : ℝ, 0 < x →
      HasSum (fun k : ℕ => φ (k : ℂ) * (-(x : ℂ)) ^ k / (k.factorial : ℂ)) (F x))
    (hint : MeasureTheory.IntegrableOn
      (fun x : ℝ => ((x : ℂ) ^ (s - 1) * F x : ℂ))
      (Set.Ioi (0 : ℝ)) MeasureTheory.volume)
    : ∫ x in Set.Ioi (0 : ℝ), ((x : ℂ) ^ (s - 1) * F x) ∂MeasureTheory.volume
      = Complex.Gamma s * φ (-s) := by
  let G := fun x : ℝ => ∑' k : ℕ, φ (k : ℂ) * (-(x : ℂ)) ^ k / (k.factorial : ℂ)
  have hG : Measurable G := Measurable.tsum fun k => by fun_prop
  have he (x : ℝ) (hx : 0 < x) : G x = F x := (hF x hx).tsum_eq
  have hGsum (x : ℝ) (hx : 0 < x) := (he x hx).symm ▸ hF x hx
  have hprod (x : ℝ) (hx : x ∈ Ioi 0) : (x : ℂ) ^ (s - 1) * F x = (x : ℂ) ^ (s - 1) * G x := by
    rw [he x hx]
  have hi : MellinConvergent G s := hint.congr_fun hprod measurableSet_Ioi
  exact (setIntegral_congr_fun measurableSet_Ioi hprod).trans
    (master_measurable (ha.trans hab) (ha.trans hs.1) hs.2 hφ hgrowth hG hGsum hi)

end

end MetaMathlibExt
