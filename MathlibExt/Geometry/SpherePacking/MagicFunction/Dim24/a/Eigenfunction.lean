/-
Copyright (c) 2025 Sphere Packing in Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sphere Packing in Lean contributors
-/
/-
Attribution and modification notice (Apache License 2.0, Section 4): this file is adapted
from
`SpherePacking/MagicFunction/a/Eigenfunction.lean`
in thefundamentaltheor3m/Sphere-Packing-Lean
(https://github.com/thefundamentaltheor3m/Sphere-Packing-Lean) at commit
5df95c5124ba691f0d377dbe8a54d6972276b0ef.
Changes made: ported to Lean 4.36 and Mathlib fc4f59e5; moved the namespaces `MagicFunction` and
`SpherePacking` into `MathlibExt.Geometry.SpherePacking` and `SpherePacking.ForMathlib` into
`MathlibExt`; adapted to dimension 24 and weight -8 (the kernel `φ` of Cohn,
Kumar, Miller, Radchenko and Viazovska in place of Viazovska's `φ₀`); split the source file into
three files; adapted the proofs to the current Mathlib API and replaced helpers by Mathlib or
ATLAS declarations.
-/

module

public import MathlibExt.Geometry.SpherePacking.MagicFunction.Dim24.a.FourierI12
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
import MathlibExt.Geometry.SpherePacking.MagicFunction.Dim24.GaussianFourier

/-!
# The 24-dimensional eigenfunction `a` is a `+1` Fourier eigenfunction

After the substitution `w = -1/z`, the Fourier transform of `I₁ + I₂` (the contour from `-1` to
`i` through `-1 + i`) is the contour integral of `Φ₃'` from `1` to `i` through `1 + i`, that is
`I₃ + I₄`; the contour is moved by the Poincaré lemma on the wedge between the two paths. With
`𝓕 I₅ = I₆` and Fourier inversion for even functions this gives `𝓕 a = a` [CKMRV, Lemma 2.1].

## Main statements

* `a.Fourier.perm_I₁_I₂`: `𝓕 (I₁ + I₂) = I₃ + I₄`.
* `a.Fourier.perm_I₃_I₄`: `𝓕 (I₃ + I₄) = I₁ + I₂`.
* `a.Fourier.perm_I₆`: `𝓕 I₆ = I₅`.
* `eig_a₂₄`: `𝓕 a₂₄ = a₂₄`.

## References

* [CKMRV] H. Cohn, A. Kumar, S. D. Miller, D. Radchenko, M. Viazovska, *The sphere packing
  problem in dimension 24*, Ann. of Math. 185 (2017), arXiv:1603.06518, Section 2.
-/

namespace MathlibExt.Geometry.SpherePacking.Dim24

namespace a.Fourier

noncomputable section

open scoped FourierTransform RealInnerProductSpace Topology Interval
open a.SchwartzIntegrals SchwartzMap Filter
open MeasureTheory Set Complex Real MathlibExt.RadialSchwartz
    SpherePacking.Integration
  SpherePacking.Contour SpherePacking a.ComplexIntegrands
open MathlibExt.Geometry.SpherePacking.MagicFunction (scalarOneForm scalarOneForm_apply)
open SchwartzMap (fourierCLE_fourierCLE_of_even)

local notation "ℝ²⁴" => EuclideanSpace ℝ (Fin 24)

lemma integral_norm_permI2Kernel_bound (w : ℝ²⁴) (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) :
    (∫ x : ℝ²⁴, ‖permI2Kernel w (x, t)‖) ≤ (32 : ℝ) * ‖φ₂₄'' (-1 / (z₂line t + 1))‖ := by
  have hpow : ‖(z₂line t + 1) ^ 10‖ ≤ (32 : ℝ) := by
    have ht_sq : t ^ 2 + 1 ≤ 2 := by nlinarith [ht.1.le, ht.2]
    have hn : ‖z₂line t + 1‖ ^ 2 = t ^ 2 + 1 := by
      rw [z₂line_add_one, ← Complex.normSq_eq_norm_sq]
      simpa using Complex.normSq_add_mul_I t 1
    rw [norm_pow, show (10 : ℕ) = 2 * 5 from rfl, pow_mul, hn]
    calc (t ^ 2 + 1) ^ 5 ≤ 2 ^ 5 := pow_le_pow_left₀ (by positivity) ht_sq 5
      _ = 32 := by norm_num
  have hexp (x : ℝ²⁴) :
      ‖cexp (Real.pi * I * ((‖x‖ ^ 2 : ℝ) : ℂ) * (z₂line t : ℂ))‖ =
        rexp (-(Real.pi * (‖x‖ ^ 2))) := by
    set r : ℝ := ‖x‖ ^ 2
    simpa [r, mul_assoc, mul_left_comm, mul_comm, neg_mul] using
      (show ‖cexp ((Real.pi : ℂ) * I * (r : ℂ) * z₂line t)‖ = rexp (-Real.pi * r) by
        simp [Complex.norm_exp])
  have hnorm (x : ℝ²⁴) :
      ‖permI2Kernel w (x, t)‖ =
        ‖φ₂₄'' (-1 / (z₂line t + 1))‖ *
          (‖(z₂line t + 1) ^ 10‖ * rexp (-(Real.pi * (‖x‖ ^ 2)))) := by
    have hphase' : ‖cexp (↑(-2 * (π * ⟪x, w⟫)) * I)‖ = (1 : ℝ) :=
      Complex.norm_exp_ofReal_mul_I (-2 * (π * ⟪x, w⟫))
    rw [permI2Kernel, norm_mul, hphase', one_mul]
    dsimp only
    rw [Φ₁', norm_mul, norm_mul, hexp x, mul_assoc]
  have hgauss_one : (∫ x : ℝ²⁴, rexp (-(Real.pi * (‖x‖ ^ 2)))) = (1 : ℝ) := by
    simpa [one_mul] using
      (integral_rexp_neg_pi_mul_sq_norm₂₄ 1 (by norm_num : (0 : ℝ) < 1)).trans
        (by simp)
  have hEq :
      (∫ x : ℝ²⁴, ‖permI2Kernel w (x, t)‖) =
        ‖φ₂₄'' (-1 / (z₂line t + 1))‖ * ‖(z₂line t + 1) ^ 10‖ := by
    simp only [funext hnorm, integral_const_mul]; rw [hgauss_one]; ring
  rw [hEq, mul_comm]
  exact mul_le_mul_of_nonneg_right hpow (norm_nonneg _)

lemma integrable_integral_norm_permI2Kernel (w : ℝ²⁴) :
    Integrable (fun t : ℝ ↦ ∫ x : ℝ²⁴, ‖permI2Kernel w (x, t)‖) μIoc01 := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_pos_norm_φ₂₄''_le
  refine Integrable.mono' (g := fun _ => (32 : ℝ) * (C₀ * rexp (-π)))
    (by simpa using MeasureTheory.integrable_const (μ := μIoc01) ((32 : ℝ) * (C₀ * rexp (-π))))
    (by simpa using ((permI2Kernel_measurable (w := w)).norm.prod_swap.integral_prod_right'
      (μ := μIoc01) (ν := (volume : Measure ℝ²⁴)))) ?_
  filter_upwards [show ∀ᵐ t : ℝ ∂μIoc01, t ∈ Ioc (0 : ℝ) 1 by
      simpa [μIoc01] using (ae_restrict_mem measurableSet_Ioc : ∀ᵐ t ∂μIoc01, t ∈ Ioc (0 : ℝ) 1),
    show ∀ᵐ t : ℝ ∂μIoc01, t ≠ 1 by
      simpa [Set.mem_singleton_iff] using
        measure_eq_zero_iff_ae_notMem.1 (by simp [μIoc01] : μIoc01 ({(1 : ℝ)} : Set ℝ) = 0)]
    with t ht htne1
  have ht_lt1 : t < 1 := lt_of_le_of_ne ht.2 htne1
  have hz_half : (1 / 2 : ℝ) < (-1 / (z₂line t + 1)).im := by
    have him : ((-1 : ℂ) / ((t : ℂ) + I)).im = 1 / (t ^ 2 + 1) := by
      simpa using SpherePacking.Integration.im_neg_one_div_ofReal_add_I (t := t)
    rw [z₂line_add_one, him]
    exact SpherePacking.Integration.one_half_lt_one_div_sq_add_one_of_mem_Ioo01 ⟨ht.1, ht_lt1⟩
  have hφ := norm_φ₂₄''_le_mul_exp_neg_pi hC₀_pos.le hC₀ hz_half
  rw [Real.norm_of_nonneg (MeasureTheory.integral_nonneg fun _ => norm_nonneg _)]
  linarith [integral_norm_permI2Kernel_bound (w := w) (t := t) ht]

/-- For $w \in \mathbb{R}^{24}$, the function `permI2Kernel w`, that is
$(x, t) \mapsto e^{-2\pi i \langle x, w\rangle}\,\Phi_1'(\lVert x\rVert^2, -1 + t + i)$, is
integrable for the product of Lebesgue measure on $\mathbb{R}^{24}$ and Lebesgue measure on
$\mathbb{R}$ restricted to $(0, 1]$ (`μIoc01`). Here
$\Phi_1'(r, z) = \varphi(-1/(z+1))\,(z+1)^{10}\,e^{\pi i r z}$ (`Φ₁'`), where $\varphi$ is the
kernel `φ₂₄` extended by $0$ outside $\mathbb{H}$ (`φ₂₄''`). -/
public lemma integrable_perm_I₂_kernel (w : ℝ²⁴) :
    Integrable (permI2Kernel w) ((volume : Measure ℝ²⁴).prod μIoc01) :=
  (MeasureTheory.integrable_prod_iff' (μ := (volume : Measure ℝ²⁴)) (ν := μIoc01)
    (permI2Kernel_measurable (w := w))).2
    ⟨ae_integrable_permI2Kernel_slice (w := w), integrable_integral_norm_permI2Kernel (w := w)⟩

private lemma integral_integral_swap_muIoc01 {f : ℝ²⁴ → ℝ → ℂ} {g : ℝ → ℂ}
    (hint : Integrable (Function.uncurry f) ((volume : Measure ℝ²⁴).prod μIoc01))
    (hfg : ∀ t ∈ Set.Ioc (0 : ℝ) 1, (∫ x : ℝ²⁴, f x t) = g t) :
    (∫ x : ℝ²⁴, ∫ t : ℝ, f x t ∂μIoc01) = ∫ t : ℝ, g t ∂μIoc01 := by
  rw [show (∫ x : ℝ²⁴, ∫ t : ℝ, f x t ∂μIoc01) =
      ∫ t : ℝ, ∫ x : ℝ²⁴, f x t ∂(volume : Measure ℝ²⁴) ∂μIoc01 from by
    simpa using (MeasureTheory.integral_integral_swap (μ := volume) (ν := μIoc01) hint)]
  refine MeasureTheory.integral_congr_ae <|
    (ae_restrict_iff' (μ := (volume : Measure ℝ)) measurableSet_Ioc).2 <|
      Filter.Eventually.of_forall fun t ht => by simp [hfg t ht]

private lemma curveIntegral_segment_scalarOneForm_eq_intervalIntegral
    (Φ : ℂ → ℂ) (zline : ℝ → ℂ) (a b : ℂ)
    (hzline : ∀ t : ℝ, AffineMap.lineMap a b t = zline t) :
    (∫ᶜ z in Path.segment a b, scalarOneForm Φ z) =
      ∫ t in Ioc (0 : ℝ) 1, Φ (zline t) * (b - a) := by
  rw [MathlibExt.Geometry.SpherePacking.Contour.curveIntegral_segment_eq_intervalIntegral a b Φ
    zline (fun t _ => hzline t), intervalIntegral.integral_of_le zero_le_one]
  exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun _ => mul_comm _ _)

private lemma fourier_eq_curveIntegral_segment_of
    {I_fn : ℝ²⁴ → ℂ} {I' : ℝ → ℂ} {Φ_fourier : ℝ → ℂ → ℂ}
    {permIKernel : ℝ²⁴ → ℝ²⁴ × ℝ → ℂ} {zline : ℝ → ℂ} (a b : ℂ) (w : ℝ²⁴)
    (I_apply : ∀ x : ℝ²⁴, I_fn x = I' (‖x‖ ^ 2))
    (hI' : ∀ x : ℝ²⁴,
      cexp (↑(-2 * (π * ⟪x, w⟫)) * I) * I' (‖x‖ ^ 2) =
        ∫ t in Ioc (0 : ℝ) 1, permIKernel w (x, t))
    (hint : Integrable (Function.uncurry fun x t ↦ permIKernel w (x, t))
      ((volume : Measure ℝ²⁴).prod μIoc01))
    (hslice : ∀ t ∈ Ioc (0 : ℝ) 1,
      (∫ x : ℝ²⁴, permIKernel w (x, t)) = Φ_fourier (‖w‖ ^ 2) (zline t) * (b - a))
    (hzline : ∀ t : ℝ, AffineMap.lineMap a b t = zline t) :
    𝓕 I_fn w = (∫ᶜ z in Path.segment a b, scalarOneForm (Φ_fourier (‖w‖ ^ 2)) z) := by
  rw [fourier_eq' I_fn w]
  simp only [smul_eq_mul, I_apply, mul_assoc]
  calc
    (∫ x : ℝ²⁴, cexp (↑(-2 * (π * ⟪x, w⟫)) * I) * I' (‖x‖ ^ 2)) =
        ∫ x : ℝ²⁴, ∫ t in Ioc (0 : ℝ) 1, permIKernel w (x, t) :=
      MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hI')
    _ = ∫ t in Ioc (0 : ℝ) 1, Φ_fourier (‖w‖ ^ 2) (zline t) * (b - a) := by
        simpa [μIoc01] using integral_integral_swap_muIoc01 hint hslice
    _ = (∫ᶜ z in Path.segment a b, scalarOneForm (Φ_fourier (‖w‖ ^ 2)) z) :=
        (curveIntegral_segment_scalarOneForm_eq_intervalIntegral (Φ_fourier (‖w‖ ^ 2))
          zline a b hzline).symm

/-- For $w \in \mathbb{R}^{24}$, the Fourier transform
$\mathcal{F} I_1(w) = \int_{\mathbb{R}^{24}} e^{-2\pi i \langle x, w\rangle} I_1(x)\,dx$ of the
function $I_1(x) = I_1'(\lVert x\rVert^2)$ (`I₁`, with $I_1'$ the contour piece `I₂₄₁'`) equals the
curve integral of $\Phi_1^{\mathcal{F}}(\lVert w\rVert^2, z)\,dz$ along the segment from $-1$ to
$-1 + i$. Here
$\Phi_1^{\mathcal{F}}(r, z) = \varphi(-1/(z+1))\,(z+1)^{10}\,(i/z)^{12}\,e^{-\pi i r/z}$
(`Φ₁_fourier`), where $\varphi$ is the kernel `φ₂₄` extended by $0$ outside $\mathbb{H}$. -/
public lemma fourier_I₁_eq_curveIntegral (w : ℝ²⁴) :
    (𝓕 (I₁ : ℝ²⁴ → ℂ)) w =
      (∫ᶜ z in Path.segment (-1 : ℂ) ((-1 : ℂ) + I), scalarOneForm (Φ₁_fourier (‖w‖ ^ 2)) z) := by
  refine fourier_eq_curveIntegral_segment_of (a := (-1 : ℂ)) (b := (-1 : ℂ) + I)
    (w := w) (zline := z₁line) (I' := I₂₄₁') (Φ_fourier := Φ₁_fourier)
    (permIKernel := permI1Kernel) I₁_apply ?_
    (integrable_perm_I₁_kernel (w := w)) ?_ lineMap_z₁line
  · intro x
    have h1 : I₂₄₁' (‖x‖ ^ 2) = ∫ t in Ioc (0 : ℝ) 1, (I : ℂ) * Φ₁' (‖x‖ ^ 2) (z₁line t) := by
      rw [I₂₄₁'_eq_curveIntegral_segment, curveIntegral_segment_scalarOneForm_eq_intervalIntegral
        (Φ₁' (‖x‖ ^ 2)) z₁line (-1 : ℂ) ((-1 : ℂ) + I) lineMap_z₁line]
      exact MeasureTheory.integral_congr_ae (.of_forall fun t => by ring)
    rw [h1, ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_congr_ae (.of_forall fun t => ?_)
    simp [permI1Kernel]
  · intro t ht
    rw [show ((-1 : ℂ) + I) - (-1 : ℂ) = I from by ring, mul_comm]
    simpa using integral_permI1Kernel_x (w := w) (t := t) ht

/-- For $w \in \mathbb{R}^{24}$, the Fourier transform
$\mathcal{F} I_2(w) = \int_{\mathbb{R}^{24}} e^{-2\pi i \langle x, w\rangle} I_2(x)\,dx$ of the
function $I_2(x) = I_2'(\lVert x\rVert^2)$ (`I₂`, with $I_2'$ the contour piece `I₂₄₂'`) equals the
curve integral of $\Phi_1^{\mathcal{F}}(\lVert w\rVert^2, z)\,dz$ along the segment from $-1 + i$
to $i$. Here
$\Phi_1^{\mathcal{F}}(r, z) = \varphi(-1/(z+1))\,(z+1)^{10}\,(i/z)^{12}\,e^{-\pi i r/z}$
(`Φ₁_fourier`), where $\varphi$ is the kernel `φ₂₄` extended by $0$ outside $\mathbb{H}$. -/
public lemma fourier_I₂_eq_curveIntegral (w : ℝ²⁴) :
    (𝓕 (I₂ : ℝ²⁴ → ℂ)) w =
      (∫ᶜ z in Path.segment ((-1 : ℂ) + I) I, scalarOneForm (Φ₁_fourier (‖w‖ ^ 2)) z) := by
  refine fourier_eq_curveIntegral_segment_of (a := (-1 : ℂ) + I) (b := (I : ℂ))
    (w := w) (zline := z₂line) (I' := I₂₄₂') (Φ_fourier := Φ₁_fourier)
    (permIKernel := permI2Kernel) I₂_apply ?_
    (integrable_perm_I₂_kernel (w := w)) ?_ lineMap_z₂line
  · intro x
    have h2 : I₂₄₂' (‖x‖ ^ 2) = ∫ t in Ioc (0 : ℝ) 1, Φ₁' (‖x‖ ^ 2) (z₂line t) := by
      rw [I₂₄₂'_eq_curveIntegral_segment, curveIntegral_segment_scalarOneForm_eq_intervalIntegral
        (Φ₁' (‖x‖ ^ 2)) z₂line ((-1 : ℂ) + I) (I : ℂ) lineMap_z₂line,
        show (I : ℂ) - ((-1 : ℂ) + I) = 1 from by ring]
      refine MeasureTheory.integral_congr_ae (.of_forall fun t => ?_)
      ring
    rw [h2, ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_congr_ae (.of_forall fun t => ?_)
    simp only [permI2Kernel]
  · intro t _
    rw [show (I : ℂ) - ((-1 : ℂ) + I) = 1 from by ring, mul_one]
    simpa using integral_permI2Kernel_x (w := w) (t := t)

/-- `φ₂₄ τ → 0` as `Im τ → ∞`. -/
private lemma tendsto_φ₂₄_atImInfty : Tendsto φ₂₄ UpperHalfPlane.atImInfty (𝓝 0) := by
  obtain ⟨C₀, -, hC₀⟩ := exists_pos_norm_φ₂₄''_le
  have hlim : Tendsto (fun z : UpperHalfPlane => C₀ * Real.exp (-2 * π * z.im))
      UpperHalfPlane.atImInfty (𝓝 0) := by
    have h : Tendsto (fun z : UpperHalfPlane => -2 * π * z.im) UpperHalfPlane.atImInfty atBot :=
      (Filter.tendsto_comap : Tendsto UpperHalfPlane.im UpperHalfPlane.atImInfty
        atTop).const_mul_atTop_of_neg (by linarith [Real.pi_pos])
    have := (Real.tendsto_exp_atBot.comp h).const_mul C₀
    rwa [mul_zero] at this
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [(UpperHalfPlane.atImInfty_mem {z : UpperHalfPlane | 1 ≤ z.im}).2
    ⟨1, fun _ hz => hz⟩] with z hz
  simpa [φ₂₄''_coe] using hC₀ z (lt_of_lt_of_le (by norm_num) hz)

/-- The Möbius map `τ ↦ -1 / (τ - 1)` of the upper half-plane. -/
private def negInvSubOne (τ : UpperHalfPlane) : UpperHalfPlane :=
  ⟨-1 / ((τ : ℂ) - 1), by
    rw [neg_div, one_div, ← inv_neg]
    exact UpperHalfPlane.im_inv_neg_coe_pos ⟨(τ : ℂ) - 1, by simpa using τ.im_pos⟩⟩

/-- For $r \in \mathbb{R}$, $\Phi_3'(r, z) = \varphi(-1/(z-1))\,(z-1)^{10}\,e^{\pi i r z}$ (`Φ₃'`)
tends to $0$ as $z \to 1$ within the closure of the wedge $W$ (`wedgeSet`) of the $z \in \mathbb{C}$
with $\operatorname{Im} z > 0$ and $\lvert \operatorname{Re} z - 1\rvert < \operatorname{Im} z$.
Here $\varphi$ is the kernel `φ₂₄` extended by $0$ outside $\mathbb{H}$ (`φ₂₄''`). -/
public lemma tendsto_Φ₃'_one_within_closure_wedgeSet (r : ℝ) :
    Tendsto (Φ₃' r) (𝓝[closure wedgeSet] (1 : ℂ)) (𝓝 0) :=
  MathlibExt.Geometry.SpherePacking.Contour.tendsto_Ψ₁'_one_within_closure_wedgeSet_of
    (ψS := fun τ => -φ₂₄ τ) (ψT' := fun z => φ₂₄'' (-1 / (z - 1)) * (z - 1) ^ 10)
    (Ψ₁' := Φ₃') (gAct := negInvSubOne) (k := 10) (by norm_num) (fun _ _ => rfl) (by simp)
    (by simpa using tendsto_φ₂₄_atImInfty.neg)
    (fun {z} _ => by
      change (-1 / (z - 1)).im = _
      simp [div_eq_mul_inv, Complex.inv_im, sub_eq_add_neg])
    (fun {z} hz => by
      rw [neg_neg, ← φ₂₄''_coe]
      rfl)
    mem_upperHalfPlane_of_mem_closure_wedgeSet_ne_one
    (fun {z} hz => by simpa using closure_wedgeSet_subset_abs_re_sub_one_le_im (a := z) hz) r

/-- For $r \in \mathbb{R}$, the one-form $\omega = \Phi_3'(r, z)\,dz$ (`scalarOneForm (Φ₃' r)`) is
real-differentiable on the wedge $W$ (`wedgeSet`) of the $z \in \mathbb{C}$ with
$\operatorname{Im} z > 0$ and $\lvert \operatorname{Re} z - 1\rvert < \operatorname{Im} z$, and
continuous on its closure.
Here $\Phi_3'(r, z) = \varphi(-1/(z-1))\,(z-1)^{10}\,e^{\pi i r z}$ (`Φ₃'`), where $\varphi$ is the
kernel `φ₂₄` extended by $0$ outside $\mathbb{H}$. -/
public lemma diffContOnCl_ω_wedgeSet (r : ℝ) :
    DiffContOnCl ℝ (scalarOneForm (Φ₃' r)) wedgeSet :=
  MagicFunction.diffContOnCl_scalarOneForm (s := wedgeSet) <| by
    refine ⟨((Φ₃'_contDiffOn (r := r)).differentiableOn
        (by simp)).mono wedgeSet_subset_upperHalfPlaneSet, fun z hz => ?_⟩
    by_cases h1 : z = (1 : ℂ)
    · subst h1
      have hval : Φ₃' r (1 : ℂ) = 0 := by simp [Φ₃']
      simpa [ContinuousWithinAt, hval] using tendsto_Φ₃'_one_within_closure_wedgeSet (r := r)
    · have hzU : z ∈ UpperHalfPlane.upperHalfPlaneSet :=
        mem_upperHalfPlane_of_mem_closure_wedgeSet_ne_one hz h1
      exact ((Φ₃'_contDiffOn (r := r)).continuousOn.continuousAt
        (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hzU)).continuousWithinAt

/-- For $r \in \mathbb{R}$, the one-form $\omega = \Phi_3'(r, z)\,dz$ (`scalarOneForm (Φ₃' r)`) is
closed on the wedge $W$ (`wedgeSet`) of the $z \in \mathbb{C}$ with $\operatorname{Im} z > 0$ and
$\lvert \operatorname{Re} z - 1\rvert < \operatorname{Im} z$: for every $x \in W$ and all $u$, $v$
in the tangent cone of $W$ at $x$, $D\omega(x)(u)(v) = D\omega(x)(v)(u)$, where $D\omega(x)$ is the
real derivative of $\omega$ within $W$ at $x$. Here
$\Phi_3'(r, z) = \varphi(-1/(z-1))\,(z-1)^{10}\,e^{\pi i r z}$ (`Φ₃'`), where $\varphi$ is the
kernel `φ₂₄` extended by $0$ outside $\mathbb{H}$. -/
public lemma fderivWithin_ω_wedgeSet_symm (r : ℝ) :
    ∀ x ∈ wedgeSet, ∀ u ∈ tangentConeAt ℝ wedgeSet x, ∀ v ∈ tangentConeAt ℝ wedgeSet x,
      fderivWithin ℝ (scalarOneForm (Φ₃' r)) wedgeSet x u v =
        fderivWithin ℝ (scalarOneForm (Φ₃' r)) wedgeSet x v u := by
  intro x hx _ _ _ _
  have hfdiff : DifferentiableAt ℂ (Φ₃' r) x :=
    (Φ₃'_holo (r := r)).differentiableAt
      (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds (wedgeSet_subset_upperHalfPlaneSet hx))
  exact MagicFunction.fderivWithin_scalarOneForm_symm_of_isOpen
    (s := wedgeSet) isOpen_wedgeSet hx (hfdiff := hfdiff)

private lemma perm_I12_contour (r : ℝ) :
    (∫ᶜ z in Path.segment (-1 : ℂ) ((-1 : ℂ) + Complex.I), scalarOneForm (Φ₁_fourier r) z) +
        ∫ᶜ z in Path.segment ((-1 : ℂ) + Complex.I) Complex.I, scalarOneForm (Φ₁_fourier r) z =
      (∫ᶜ z in Path.segment (1 : ℂ) ((1 : ℂ) + Complex.I), scalarOneForm (Φ₃' r) z) +
          ∫ᶜ z in Path.segment ((1 : ℂ) + Complex.I) Complex.I, scalarOneForm (Φ₃' r) z :=
  perm_I12_contour_mobiusInv_wedgeSet (Ψ₁_fourier := Φ₁_fourier) (Ψ₁' := Φ₃')
    (Ψ₁_fourier_eq_deriv_mul := Φ₁_fourier_eq_deriv_mobiusInv_mul_Φ₃')
    (closed_ω_wedgeSet := fun r =>
      ⟨diffContOnCl_ω_wedgeSet (r := r), fderivWithin_ω_wedgeSet_symm (r := r)⟩)
    (r := r)

/-- The Fourier transform on the Schwartz space $\mathcal{S}(\mathbb{R}^{24}, \mathbb{C})$,
$\mathcal{F} f(w) = \int_{\mathbb{R}^{24}} e^{-2\pi i \langle x, w\rangle} f(x)\,dx$, maps
$I_1 + I_2$ to $I_3 + I_4$ [CKMRV, proof of Lemma 2.1]. Here $I_j(x) = I_j'(\lVert x\rVert^2)$
(`I₁`, …, `I₄`) for the contour pieces $I_j'$ (`I₂₄₁'`, …, `I₂₄₄'`). -/
public theorem perm_I₁_I₂ :
    FourierTransform.fourierCLE ℂ (SchwartzMap ℝ²⁴ ℂ) (I₁ + I₂ : SchwartzMap ℝ²⁴ ℂ) =
      (I₃ + I₄ : SchwartzMap ℝ²⁴ ℂ) := by
  ext w
  simp only [FourierTransform.fourierCLE_apply, FourierAdd.fourier_add, add_apply, I₃_apply,
    I₄_apply, fourier_coe]
  rw [fourier_I₁_eq_curveIntegral (w := w), fourier_I₂_eq_curveIntegral (w := w),
    I₂₄₃'_add_I₂₄₄'_eq_curveIntegral_segments (r := ‖w‖ ^ 2)]
  simpa using perm_I12_contour (r := ‖w‖ ^ 2)

/-- The Fourier transform on the Schwartz space $\mathcal{S}(\mathbb{R}^{24}, \mathbb{C})$,
$\mathcal{F} f(w) = \int_{\mathbb{R}^{24}} e^{-2\pi i \langle x, w\rangle} f(x)\,dx$, maps
$I_3 + I_4$ to $I_1 + I_2$. Here $I_j(x) = I_j'(\lVert x\rVert^2)$ (`I₁`, …, `I₄`) for the contour
pieces $I_j'$ (`I₂₄₁'`, …, `I₂₄₄'`). -/
public theorem perm_I₃_I₄ :
    FourierTransform.fourierCLE ℂ (SchwartzMap ℝ²⁴ ℂ) (I₃ + I₄ : SchwartzMap ℝ²⁴ ℂ) =
      (I₁ + I₂ : SchwartzMap ℝ²⁴ ℂ) := by
  rw [← perm_I₁_I₂]
  simpa using fourierCLE_fourierCLE_of_even (I₁ + I₂) fun _ => by simp [I₁, I₂]

/-- The Fourier transform on the Schwartz space $\mathcal{S}(\mathbb{R}^{24}, \mathbb{C})$,
$\mathcal{F} f(w) = \int_{\mathbb{R}^{24}} e^{-2\pi i \langle x, w\rangle} f(x)\,dx$, maps $I_6$ to
$I_5$. Here $I_j(x) = I_j'(\lVert x\rVert^2)$ (`I₅`, `I₆`) for the contour pieces $I_j'$ (`I₂₄₅'`,
`I₂₄₆'`). -/
public theorem perm_I₆ : FourierTransform.fourierCLE ℂ (SchwartzMap ℝ²⁴ ℂ) I₆ = I₅ := by
  simpa [← perm_I₅] using fourierCLE_fourierCLE_of_even I₅ fun _ => by
    simp [I₅, RadialSchwartz.schwartzMap_multidimensional_of_schwartzMap_real, compCLM_apply]

end

end a.Fourier

open a.SchwartzIntegrals a.Fourier in
/-- The $+1$ eigenfunction $a$ of the 24-dimensional magic function (`a₂₄`), the Schwartz function
on $\mathbb{R}^{24}$ with $a(x) = a'(\lVert x\rVert^2)$ for the radial profile
$a' = I_1' + \dots + I_6'$ (`a₂₄'`), is fixed by the Fourier transform on
$\mathcal{S}(\mathbb{R}^{24}, \mathbb{C})$,
$\mathcal{F} f(w) = \int_{\mathbb{R}^{24}} e^{-2\pi i \langle x, w\rangle} f(x)\,dx$: that is,
$\mathcal{F} a = a$ [CKMRV, Lemma 2.1]. -/
public theorem eig_a₂₄ :
    FourierTransform.fourierCLE ℂ (SchwartzMap (EuclideanSpace ℝ (Fin 24)) ℂ) a₂₄ = a₂₄ := by
  rw [a₂₄_eq_sum,
    show I₁ + I₂ + I₃ + I₄ + I₅ + I₆ = (I₁ + I₂) + (I₃ + I₄) + I₅ + I₆ by ac_rfl,
    map_add, map_add, map_add, perm_I₁_I₂, perm_I₅, perm_I₃_I₄, perm_I₆]
  ac_rfl

end MathlibExt.Geometry.SpherePacking.Dim24
