/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# A sector bound for integrals of coercive bounded operator fields

Let `A x` be a measurable family of operators on `ℂ^d` with `‖A x‖ ≤ M` and coercivity
`m ‖ξ‖² ≤ Re ⟪A x ξ, ξ⟫` (`0 < m`). Then for any `g` with integrable `⟪A x (g x), g x⟫`, the integral
`I = ∫ ⟪A x (g x), g x⟫ dμ` lies in the sector `|Im I| ≤ √((M/m)² − 1) · Re I`.

## Main declarations

* `MeasureTheory.abs_im_integral_inner_le_of_coercive`
-/

@[expose] public section

open scoped ComplexConjugate
open MeasureTheory

private lemma complex_im_bound {z : ℂ} {m M : ℝ}
    (hm : 0 < m) (hM : 0 ≤ M) (hre : m ≤ z.re) (hnorm : ‖z‖ ≤ M) :
    |z.im| ≤ Real.sqrt (M ^ 2 - m ^ 2) / m * z.re := by
  have hmM : m ≤ M := by
    calc
      m ≤ z.re := hre
      _ ≤ |z.re| := le_abs_self _
      _ ≤ ‖z‖ := Complex.abs_re_le_norm z
      _ ≤ M := hnorm
  have hrad : 0 ≤ M ^ 2 - m ^ 2 := by nlinarith
  have hsqnorm : ‖z‖ ^ 2 ≤ M ^ 2 := by nlinarith [norm_nonneg z]
  have himsq : z.im ^ 2 ≤ M ^ 2 - m ^ 2 := by
    rw [← Complex.sq_norm_sub_sq_re]
    nlinarith
  have him : |z.im| ≤ Real.sqrt (M ^ 2 - m ^ 2) := by
    apply abs_le_of_sq_le_sq
    · rw [Real.sq_sqrt hrad]
      exact himsq
    · exact Real.sqrt_nonneg _
  have hfactor : 0 ≤ Real.sqrt (M ^ 2 - m ^ 2) / m := by positivity
  calc
    |z.im| ≤ Real.sqrt (M ^ 2 - m ^ 2) := him
    _ = Real.sqrt (M ^ 2 - m ^ 2) / m * m := by field_simp
    _ ≤ Real.sqrt (M ^ 2 - m ^ 2) / m * z.re :=
      mul_le_mul_of_nonneg_left hre hfactor

private lemma pointwise_numerical_range_bound
    {d : Type*} [Fintype d]
    (T : (EuclideanSpace ℂ d) →L[ℂ] (EuclideanSpace ℂ d)) (m M : ℝ)
    (hm : 0 < m) (hM : 0 ≤ M) (hcoercive : ∀ x, m * ‖x‖ ^ 2 ≤ (inner ℂ (T x) x).re)
    (hbound : ‖T‖ ≤ M) (x : EuclideanSpace ℂ d) :
    |(inner ℂ (T x) x).im| ≤
      Real.sqrt (M ^ 2 - m ^ 2) / m * (inner ℂ (T x) x).re := by
  by_cases hx : x = 0
  · simp [hx]
  · have hnormx : 0 < ‖x‖ := norm_pos_iff.mpr hx
    let y : EuclideanSpace ℂ d := (‖x‖ : ℂ)⁻¹ • x
    have hynorm : ‖y‖ = 1 := by
      simp [y, norm_smul, norm_inv, hnormx.ne']
    have hyre : m ≤ (inner ℂ (T y) y).re := by
      simpa [hynorm] using hcoercive y
    have hynormT : ‖inner ℂ (T y) y‖ ≤ M := by
      calc
        ‖inner ℂ (T y) y‖ ≤ ‖T y‖ * ‖y‖ := norm_inner_le_norm _ _
        _ ≤ (‖T‖ * ‖y‖) * ‖y‖ :=
          mul_le_mul_of_nonneg_right (T.le_opNorm y) (norm_nonneg y)
        _ ≤ M * ‖y‖ * ‖y‖ := by gcongr
        _ = M := by rw [hynorm]; ring
    have hy := complex_im_bound hm hM hyre hynormT
    have hxy : x = (‖x‖ : ℂ) • y := by
      simp [y, smul_smul, hnormx.ne']
    have hscale : inner ℂ (T x) x = ((‖x‖ * ‖x‖ : ℝ) : ℂ) * inner ℂ (T y) y := by
      conv_lhs => rw [hxy]
      rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
      rw [Complex.ofReal_mul, mul_assoc]
    rw [hscale]
    norm_num only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero]
    have hsq : 0 ≤ ‖x‖ * ‖x‖ := mul_self_nonneg ‖x‖
    calc
      |‖x‖ * ‖x‖ * (inner ℂ (T y) y).im| =
          (‖x‖ * ‖x‖) * |(inner ℂ (T y) y).im| := by
        rw [abs_mul, abs_of_nonneg hsq]
      _ ≤ (‖x‖ * ‖x‖) *
          (Real.sqrt (M ^ 2 - m ^ 2) / m * (inner ℂ (T y) y).re) :=
        mul_le_mul_of_nonneg_left hy hsq
      _ = Real.sqrt (M ^ 2 - m ^ 2) / m *
          (‖x‖ * ‖x‖ * (inner ℂ (T y) y).re) := by ring
      _ = Real.sqrt (M ^ 2 - m ^ 2) / m *
          (‖x‖ * ‖x‖ * (inner ℂ (T y) y).re - 0) := by rw [sub_zero]

private lemma sector_coefficient_eq {m M : ℝ} (hm : 0 < m) (hmM : m ≤ M) :
    Real.sqrt (M ^ 2 - m ^ 2) / m = Real.sqrt ((M / m) ^ 2 - 1) := by
  have h₁ : 0 ≤ M ^ 2 - m ^ 2 := by nlinarith
  have h₂ : 0 ≤ (M / m) ^ 2 - 1 := by
    rw [div_pow]
    apply sub_nonneg.mpr
    rw [one_le_div (sq_pos_of_pos hm)]
    nlinarith
  have hs₁ : (Real.sqrt (M ^ 2 - m ^ 2) / m) ^ 2 = (M / m) ^ 2 - 1 := by
    rw [div_pow, Real.sq_sqrt h₁]
    field_simp
  have hs₂ : (Real.sqrt ((M / m) ^ 2 - 1)) ^ 2 = (M / m) ^ 2 - 1 :=
    Real.sq_sqrt h₂
  have hn₁ : 0 ≤ Real.sqrt (M ^ 2 - m ^ 2) / m := by positivity
  have hn₂ : 0 ≤ Real.sqrt ((M / m) ^ 2 - 1) := Real.sqrt_nonneg _
  nlinarith

private lemma integrated_numerical_range_bound
    {X d : Type*} [MeasurableSpace X] [Fintype d]
    (μ : Measure X) (A : X → (EuclideanSpace ℂ d) →L[ℂ] (EuclideanSpace ℂ d)) (g : X → EuclideanSpace ℂ d)
    (m M : ℝ) (hm : 0 < m) (hmM : m ≤ M)
    (hA : ∀ᵐ x ∂μ, ‖A x‖ ≤ M ∧
      ∀ ξ : EuclideanSpace ℂ d, m * ‖ξ‖ ^ 2 ≤ (inner ℂ (A x ξ) ξ).re)
    (hint : Integrable (fun x => inner ℂ (A x (g x)) (g x)) μ) :
    |(∫ x, inner ℂ (A x (g x)) (g x) ∂μ).im| ≤
      Real.sqrt ((M / m) ^ 2 - 1) *
        (∫ x, inner ℂ (A x (g x)) (g x) ∂μ).re := by
  let f : X → ℂ := fun x => inner ℂ (A x (g x)) (g x)
  let c : ℝ := Real.sqrt (M ^ 2 - m ^ 2) / m
  have hc : 0 ≤ c := by
    dsimp [c]
    positivity
  have him : ∀ᵐ x ∂μ, |(f x).im| ≤ c * (f x).re := by
    filter_upwards [hA] with x hx
    exact pointwise_numerical_range_bound (A x) m M hm (le_trans (le_of_lt hm) hmM) hx.2 hx.1 (g x)
  have hreint : Integrable (fun x => (f x).re) μ := hint.re
  have himint : Integrable (fun x => (f x).im) μ := hint.im
  have habsim : Integrable (fun x => |(f x).im|) μ := himint.abs
  have hcre : Integrable (fun x => c * (f x).re) μ := hreint.const_mul c
  have hmajor : ∫ x, |(f x).im| ∂μ ≤ ∫ x, c * (f x).re ∂μ :=
    integral_mono_ae habsim hcre him
  have habsint : |∫ x, (f x).im ∂μ| ≤ ∫ x, |(f x).im| ∂μ :=
    abs_integral_le_integral_abs
  have hfinal : |∫ x, (f x).im ∂μ| ≤ c * ∫ x, (f x).re ∂μ := by
    calc
      |∫ x, (f x).im ∂μ| ≤ ∫ x, |(f x).im| ∂μ := habsint
      _ ≤ ∫ x, c * (f x).re ∂μ := hmajor
      _ = c * ∫ x, (f x).re ∂μ := integral_const_mul c _
  change |(∫ x, f x ∂μ).im| ≤ Real.sqrt ((M / m) ^ 2 - 1) * (∫ x, f x ∂μ).re
  have hfint : Integrable f μ := hint
  have him_eq : (∫ x, f x ∂μ).im = ∫ x, (f x).im ∂μ := (integral_im hfint).symm
  have hre_eq : (∫ x, f x ∂μ).re = ∫ x, (f x).re ∂μ := (integral_re hfint).symm
  rw [← sector_coefficient_eq hm hmM]
  change |(∫ x, f x ∂μ).im| ≤ c * (∫ x, f x ∂μ).re
  rw [him_eq, hre_eq]
  exact hfinal

namespace MeasureTheory

/-- For a family of operators on `ℂ^d` with `0 < m`, `‖A x‖ ≤ M` and `m ‖ξ‖² ≤ Re ⟪A x ξ, ξ⟫`, and with the scalar integrand integrable, the integral
`I = ∫ ⟪A x (g x), g x⟫` satisfies `|Im I| ≤ √((M/m)² - 1) · Re I`. -/
theorem abs_im_integral_inner_le_of_coercive
    {X d : Type*} [MeasurableSpace X] [Fintype d] [Nonempty d]
    (μ : Measure X) (A : X → (EuclideanSpace ℂ d) →L[ℂ] (EuclideanSpace ℂ d))
    (g : X → EuclideanSpace ℂ d)
    (m M : ℝ) (hm : 0 < m)
    (hA : ∀ᵐ x ∂μ, ‖A x‖ ≤ M ∧
      ∀ ξ : EuclideanSpace ℂ d, m * ‖ξ‖ ^ 2 ≤ (inner ℂ (A x ξ) ξ).re)
    (hint : Integrable (fun x => inner ℂ (A x (g x)) (g x)) μ) :
    |(∫ x, inner ℂ (A x (g x)) (g x) ∂μ).im| ≤
      Real.sqrt ((M / m) ^ 2 - 1) *
        (∫ x, inner ℂ (A x (g x)) (g x) ∂μ).re := by
  classical
  by_cases hmM : m ≤ M
  · exact integrated_numerical_range_bound μ A g m M hm hmM hA hint
  · have hfalse : ∀ᵐ x ∂μ, False := by
      filter_upwards [hA] with x hx
      let e : EuclideanSpace ℂ d := PiLp.single (2 : ENNReal) (Classical.arbitrary d) 1
      have he : ‖e‖ = 1 := by simp [e, PiLp.norm_single]
      have hre : m ≤ (inner ℂ (A x e) e).re := by
        simpa [he] using hx.2 e
      have hupper : (inner ℂ (A x e) e).re ≤ M := by
        calc
          (inner ℂ (A x e) e).re ≤ |(inner ℂ (A x e) e).re| := le_abs_self _
          _ ≤ ‖inner ℂ (A x e) e‖ := Complex.abs_re_le_norm _
          _ ≤ ‖A x e‖ * ‖e‖ := norm_inner_le_norm _ _
          _ ≤ (‖A x‖ * ‖e‖) * ‖e‖ :=
            mul_le_mul_of_nonneg_right ((A x).le_opNorm _) (norm_nonneg _)
          _ ≤ (M * ‖e‖) * ‖e‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hx.1 (norm_nonneg _)) (norm_nonneg _)
          _ = M := by rw [he]; ring
      exact hmM (hre.trans hupper)
    have hnull : μ = 0 := by
      rw [← MeasureTheory.ae_eq_bot]
      exact Filter.eventually_false_iff_eq_bot.mp hfalse
    subst μ
    simp

end MeasureTheory
