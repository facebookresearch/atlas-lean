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
three files; adapted the proofs to the current Mathlib API and replaced helpers by Mathlib or ATLAS
declarations.
-/

module

public import MathlibExt.Geometry.SpherePacking.MagicFunction.Dim24.a.Schwartz
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import MathlibExt.Analysis.SpecialFunctions.Gaussian.EvenDimFourier

/-!
# The Fourier transform of the piece `I₅` of the 24-dimensional eigenfunction

After the inversion `t ↦ 1/t`, the piece `I₂₄₅'` is an integral over `s ≥ 1` of the Gaussians
`x ↦ e^{-π‖x‖²/s}` on `ℝ²⁴` against `-i φ(is) s⁻¹²`. The Fourier transform of such a Gaussian in
dimension `24` is `s¹² e^{-π‖w‖²s}`, so the factor `s⁻¹²` cancels and the Fourier transform of
`I₅` is `I₆` [CKMRV, proof of Lemma 2.1].

## Main statements

* `a.Fourier.perm_I₅`: `𝓕 I₅ = I₆`.

## References

* [CKMRV] H. Cohn, A. Kumar, S. D. Miller, D. Radchenko, M. Viazovska, *The sphere packing
  problem in dimension 24*, Ann. of Math. 185 (2017), arXiv:1603.06518, Section 2.
-/

open MathlibExt.Gaussian

namespace MathlibExt.Geometry.SpherePacking.Dim24

namespace a.IntegralEstimates.I₅

open Complex Real Set MeasureTheory
open SpherePacking.Integration.InvChangeOfVariables

noncomputable section

/-- The integrand on $[1, \infty)$ obtained from the contour piece `I₂₄₅'` by the substitution
$t = 1/s$: for real $r$ and $s$,
$g(r, s) = -i\,\varphi(i s)\,s^{-12}\,e^{-\pi r/s}$, where $\varphi$ is the kernel `φ₂₄` extended by
$0$ outside $\mathbb{H}$ (`φ₂₄''`) and division by $0$ gives $0$. -/
@[expose] public def g : ℝ → ℝ → ℂ := fun r s ↦
  -I * φ₂₄'' (I * s) * (s ^ (-12 : ℤ)) * cexp (-π * r / s)

/-- For $r \in \mathbb{R}$, the contour piece $I_5'(r)$ (`I₂₄₅'`) equals
$-2 \int_1^\infty g(r, s)\,ds$, where $g(r, s) = -i\,\varphi(i s)\,s^{-12}\,e^{-\pi r/s}$ (`I₅.g`)
and $\varphi$ is the kernel `φ₂₄` extended by $0$ outside $\mathbb{H}$. -/
public theorem Complete_Change_of_Variables (r : ℝ) :
    I₂₄₅' r = -2 * ∫ s in Ici (1 : ℝ), g r s := by
  have hRecon : I₂₄₅' r = -2 * ∫ t in Ioc 0 1, |(-1 / t ^ 2)| • (g r (1 / t)) := by
    simp only [I₂₄₅'_eq_Ioc, g]
    congr 1
    refine setIntegral_congr_ae₀ nullMeasurableSet_Ioc (ae_of_all _ fun t ht ↦ ?_)
    simpa [mul_assoc, mul_left_comm, mul_comm] using
      I₃.inv_integrand_eq_integrand (t := t) ht.1 r (1 : ℂ)
  refine hRecon.trans ?_
  simpa using congrArg (fun z : ℂ ↦ (-2 : ℂ) * z)
    (integral_Ici_one_eq_integral_abs_deriv_smul (g := g r)).symm

end

end a.IntegralEstimates.I₅

namespace a.Fourier

noncomputable section

open scoped FourierTransform RealInnerProductSpace Topology
open a.SchwartzIntegrals SchwartzMap Filter a.IntegralEstimates
open MeasureTheory Set Complex Real MathlibExt.RadialSchwartz
    SpherePacking.Integration

local notation "ℝ²⁴" => EuclideanSpace ℝ (Fin 24)

/-- The function $(x, s) \mapsto g(\lVert x\rVert^2, s)$ is continuous on
$\mathbb{R}^{24} \times [1, \infty)$, where $g(r, s) = -i\,\varphi(i s)\,s^{-12}\,e^{-\pi r/s}$
(`I₅.g`) and $\varphi$ is the kernel `φ₂₄` extended by $0$ outside $\mathbb{H}$. -/
public lemma continuousOn_I₅_g :
    ContinuousOn (fun p : ℝ²⁴ × ℝ ↦ I₅.g (‖p.1‖ ^ 2) p.2) (univ ×ˢ Ici (1 : ℝ)) := by
  have hφ' : ContinuousOn (fun p : ℝ²⁴ × ℝ ↦ φ₂₄'' (I * (p.2 : ℂ))) (univ ×ˢ Ici (1 : ℝ)) :=
    a.Schwartz.I1Decay.φ₂₄''_I_mul_continuousOn.comp continuousOn_snd mapsTo_snd_prod
  have hzpow' : ContinuousOn (fun p : ℝ²⁴ × ℝ ↦ (p.2 : ℂ) ^ (-12 : ℤ)) (univ ×ˢ Ici (1 : ℝ)) :=
    a.Schwartz.I1Decay.zpow_neg_twelve_continuousOn.comp continuousOn_snd mapsTo_snd_prod
  refine ((((continuousOn_const (c := (-I : ℂ))).mul hφ').mul hzpow').mul
      (show ContinuousOn (fun p : ℝ²⁴ × ℝ ↦
          cexp ((-π : ℂ) * ((‖p.1‖ : ℂ) ^ 2) / (p.2 : ℂ))) (univ ×ˢ Ici (1 : ℝ)) from
        fun p hp ↦ by
          have hp2 : (p.2 : ℂ) ≠ 0 := mod_cast (zero_lt_one.trans_le (by simpa using hp)).ne'
          fun_prop (disch := exact hp2))).congr fun p _ ↦ ?_
  simp [I₅.g, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]

/-- For $w \in \mathbb{R}^{24}$, the phase factor $v \mapsto e^{-2\pi i \langle v, w\rangle}$ on
$\mathbb{R}^{24}$ of the Fourier transform at $w$. -/
@[expose] public def phase (w : ℝ²⁴) : ℝ²⁴ → ℂ :=
  fun v ↦ cexp ((↑(-2 * (π * ⟪v, w⟫)) : ℂ) * I)

/-- For $w \in \mathbb{R}^{24}$, the kernel of the Fourier transform of `I₅` at $w$ in the
variables $x \in \mathbb{R}^{24}$ and $s$: the function on $\mathbb{R}^{24} \times \mathbb{R}$

$$(x, s) \mapsto e^{-2\pi i \langle x, w\rangle}\, g(\lVert x\rVert^2, s),$$

where $g(r, s) = -i\,\varphi(i s)\,s^{-12}\,e^{-\pi r/s}$ (`I₅.g`) and $\varphi$ is the kernel `φ₂₄`
extended by $0$ outside $\mathbb{H}$. -/
@[expose] public def permI5Kernel (w : ℝ²⁴) : ℝ²⁴ × ℝ → ℂ :=
  fun p ↦ phase w p.1 * I₅.g (‖p.1‖ ^ 2) p.2

/-- For $w \in \mathbb{R}^{24}$, the kernel `permI5Kernel w`,
$(x, s) \mapsto e^{-2\pi i \langle x, w\rangle}\, g(\lVert x\rVert^2, s)$ with
$g(r, s) = -i\,\varphi(i s)\,s^{-12}\,e^{-\pi r/s}$ (`I₅.g`), is almost everywhere strongly
measurable for the product of Lebesgue measure on $\mathbb{R}^{24}$ and Lebesgue measure on
$\mathbb{R}$ restricted to $[1, \infty)$. -/
public lemma aestronglyMeasurable_perm_I₅_kernel (w : ℝ²⁴) :
    AEStronglyMeasurable (permI5Kernel w)
      ((volume : Measure ℝ²⁴).prod ((volume : Measure ℝ).restrict (Ici (1 : ℝ)))) := by
  have hphase : Continuous fun p : ℝ²⁴ × ℝ ↦ phase w p.1 := by unfold phase; fun_prop
  have hkernel : ContinuousOn (permI5Kernel w) (univ ×ˢ Ici (1 : ℝ)) :=
    hphase.continuousOn.fun_mul continuousOn_I₅_g
  have hμ : (volume : Measure ℝ²⁴).prod ((volume : Measure ℝ).restrict (Ici (1 : ℝ))) =
      ((volume : Measure ℝ²⁴).prod (volume : Measure ℝ)).restrict (univ ×ˢ Ici (1 : ℝ)) := by
    simpa [Measure.restrict_univ] using
      Measure.prod_restrict (μ := (volume : Measure ℝ²⁴)) (ν := (volume : Measure ℝ))
        (s := univ) (t := Ici (1 : ℝ))
  simpa [hμ] using hkernel.aestronglyMeasurable (MeasurableSet.univ.prod measurableSet_Ici)

/-- `s⁻¹² s¹² = 1` for `s ≠ 0`. -/
private lemma zpow_neg_twelve_mul_pow_twelve (s : ℝ) (hs : s ≠ 0) :
    ((s : ℂ) ^ (-12 : ℤ)) * (s ^ 12 : ℂ) = 1 := by
  simpa using zpow_neg_mul_zpow_self (a := (s : ℂ)) (n := (12 : ℤ)) (mod_cast hs)

private lemma norm_permI5Kernel_le (w : ℝ²⁴) (s : ℝ) (hs : 1 ≤ s) (x : ℝ²⁴) :
    ‖permI5Kernel w (x, s)‖ ≤ ‖φ₂₄'' (I * (s : ℂ))‖ * rexp (-π * (‖x‖ ^ 2) / s) := by
  have hnormg : ‖I₅.g (‖x‖ ^ 2) s‖ = ‖I₃.g (‖x‖ ^ 2) s‖ := by
    rw [show I₃.g (‖x‖ ^ 2) s = I₅.g (‖x‖ ^ 2) s * cexp (π * I * (‖x‖ ^ 2 : ℝ)) from by
      simp [I₃.g, I₅.g, mul_assoc, mul_left_comm, mul_comm], norm_mul,
      I24Common.norm_cexp_pi_I_mul, mul_one]
  refine (show ‖permI5Kernel w (x, s)‖ = ‖I₅.g (‖x‖ ^ 2) s‖
    by simp [permI5Kernel, phase, norm_exp]).le.trans <| hnormg.le.trans <|
    I₃.norm_g_le (r := ‖x‖ ^ 2) s hs

lemma integral_norm_permI5Kernel_bound (w : ℝ²⁴) (s : ℝ) (hs : 1 ≤ s) :
    (∫ x : ℝ²⁴, ‖permI5Kernel w (x, s)‖) ≤ ‖φ₂₄'' (I * (s : ℂ))‖ * s ^ 12 := by
  have hs0 : 0 < s := lt_of_lt_of_le (by norm_num) hs
  calc (∫ x : ℝ²⁴, ‖permI5Kernel w (x, s)‖)
      ≤ ∫ x : ℝ²⁴, ‖φ₂₄'' (I * (s : ℂ))‖ * rexp (-π * (‖x‖ ^ 2) / s) :=
        MeasureTheory.integral_mono_of_nonneg (μ := (volume : Measure ℝ²⁴))
          (.of_forall fun _ => norm_nonneg _)
          (by simpa [mul_assoc] using
            (integrable_gaussian_rexp_even (k := 12) s hs0).const_mul ‖φ₂₄'' (I * (s : ℂ))‖)
          (.of_forall (norm_permI5Kernel_le w s hs))
    _ = ‖φ₂₄'' (I * (s : ℂ))‖ * s ^ 12 := by
      rw [integral_const_mul, integral_gaussian_rexp_even (k := 12) s hs0]

lemma integrable_integral_norm_permI5Kernel (w : ℝ²⁴) :
    Integrable (fun s : ℝ ↦ ∫ x : ℝ²⁴, ‖permI5Kernel w (x, s)‖) μIciOne := by
  have hmeas :
      AEStronglyMeasurable (fun s : ℝ ↦ ∫ x : ℝ²⁴, ‖permI5Kernel w (x, s)‖) μIciOne := by
    simpa using ((by simpa [μIciOne] using aestronglyMeasurable_perm_I₅_kernel (w := w) :
      AEStronglyMeasurable (permI5Kernel w) ((volume : Measure ℝ²⁴).prod μIciOne)
      ).norm.prod_swap.integral_prod_right'
        (μ := μIciOne) (ν := (volume : Measure ℝ²⁴)))
  refine (show Integrable (fun s : ℝ ↦
        (a.Schwartz.I1Decay.Cφ : ℝ) * s ^ 12 * rexp (-2 * π * s)) μIciOne by
      simpa [μIciOne, IntegrableOn, mul_assoc, mul_left_comm, mul_comm,
          show ∀ s : ℝ, (-(2 * π) * s) = (-2 * π * s) from fun s => by ring] using
        ((integrableOn_pow_mul_exp_neg_mul_Ici (n := 12) (b := (2 * π))
          (by positivity) : IntegrableOn (fun s : ℝ ↦ s ^ 12 * rexp (-(2 * π) * s))
            (Set.Ici (1 : ℝ)) volume)).const_mul
            (a.Schwartz.I1Decay.Cφ : ℝ)).mono' hmeas <|
    (ae_restrict_iff' measurableSet_Ici).2 <| .of_forall fun s hs => ?_
  rw [Real.norm_of_nonneg (MeasureTheory.integral_nonneg fun _ => norm_nonneg _)]
  linarith [(integral_norm_permI5Kernel_bound w s hs).trans <|
    mul_le_mul_of_nonneg_right (a.Schwartz.I1Decay.norm_φ₂₄''_I_mul_le (s := s) hs)
      (pow_nonneg (le_trans (by norm_num) hs) 12)]

/-- For $w \in \mathbb{R}^{24}$, the kernel `permI5Kernel w`,
$(x, s) \mapsto e^{-2\pi i \langle x, w\rangle}\, g(\lVert x\rVert^2, s)$ with
$g(r, s) = -i\,\varphi(i s)\,s^{-12}\,e^{-\pi r/s}$ (`I₅.g`), is integrable for the product of
Lebesgue measure on $\mathbb{R}^{24}$ and Lebesgue measure on $\mathbb{R}$ restricted to
$[1, \infty)$ (`μIciOne`). Here $\varphi$ is the kernel `φ₂₄` extended by $0$ outside
$\mathbb{H}$. -/
public lemma integrable_perm_I₅_kernel (w : ℝ²⁴) :
    Integrable (permI5Kernel w) ((volume : Measure ℝ²⁴).prod μIciOne) :=
  (MeasureTheory.integrable_prod_iff' (ν := μIciOne)
    (by simpa [μIciOne] using aestronglyMeasurable_perm_I₅_kernel (w := w))).2
    ⟨(ae_restrict_iff' measurableSet_Ici).2 <| .of_forall fun s hs => by
      have hs0 : 0 < s := lt_of_lt_of_le (by norm_num) hs
      have hphase : Continuous fun x : ℝ²⁴ => phase w x := by unfold phase; fun_prop
      have hg : Continuous fun x : ℝ²⁴ => I₅.g (‖x‖ ^ 2) s := by
        simpa [continuousOn_univ, Function.comp_def] using continuousOn_I₅_g.comp
          (continuous_id.prodMk continuous_const).continuousOn
          (fun _ _ => ⟨Set.mem_univ _, hs⟩ :
            MapsTo (fun x : ℝ²⁴ => (x, s)) (univ : Set ℝ²⁴) (univ ×ˢ Ici (1 : ℝ)))
      exact (by simpa [mul_assoc] using
          (integrable_gaussian_rexp_even (k := 12) s hs0).const_mul ‖φ₂₄'' (I * (s : ℂ))‖ :
          Integrable (fun x : ℝ²⁴ ↦ ‖φ₂₄'' (I * (s : ℂ))‖ * rexp (-π * (‖x‖ ^ 2) / s))
            volume).mono'
        (hphase.fun_mul hg).aestronglyMeasurable
        (.of_forall (norm_permI5Kernel_le w s hs)),
      integrable_integral_norm_permI5Kernel w⟩

/-- Inner integral over `ℝ²⁴` of `permI5Kernel w (·, s)`: the `s¹²` of the Gaussian cancels the
factor `s⁻¹²`. -/
private lemma integral_permI5Kernel_x_eq (w : ℝ²⁴) (s : ℝ) (hs0 : 0 < s) :
    (∫ x : ℝ²⁴, permI5Kernel w (x, s)) =
      (-I) * φ₂₄'' (I * s) * cexp (-π * (‖w‖ ^ 2) * s) := by
  have hfactor :
      (fun x : ℝ²⁴ ↦ permI5Kernel w (x, s)) =
        fun x : ℝ²⁴ ↦
          ((-I) * φ₂₄'' (I * s) * ((s : ℂ) ^ (-12 : ℤ))) *
            (cexp (↑(-2 * (π * ⟪x, w⟫)) * I) * cexp (-π * (‖x‖ ^ 2) / s)) := by
    funext x; simp [permI5Kernel, phase, I₅.g]; ac_rfl
  rw [congrArg (fun F : ℝ²⁴ → ℂ => ∫ x, F x) hfactor,
    MeasureTheory.integral_const_mul,
    integral_phase_gaussian_even (k := 12) (w := w) (s := s) hs0,
    ← mul_assoc, mul_assoc (-I * φ₂₄'' (I * ↑s)) _ _,
    zpow_neg_twelve_mul_pow_twelve (s := s) hs0.ne', mul_one]

/-- The Fourier transform on the Schwartz space $\mathcal{S}(\mathbb{R}^{24}, \mathbb{C})$,
$\mathcal{F} f(w) = \int_{\mathbb{R}^{24}} e^{-2\pi i \langle x, w\rangle} f(x)\,dx$, maps $I_5$ to
$I_6$ [CKMRV, proof of Lemma 2.1]. Here $I_j(x) = I_j'(\lVert x\rVert^2)$ (`I₅`, `I₆`) for the
contour pieces $I_j'$ (`I₂₄₅'`, `I₂₄₆'`). -/
public theorem perm_I₅ : FourierTransform.fourierCLE ℂ (SchwartzMap ℝ²⁴ ℂ) I₅ = I₆ := by
  ext w
  simp only [FourierTransform.fourierCLE_apply, I₆_apply]
  change 𝓕 (I₅ : ℝ²⁴ → ℂ) w = _
  rw [fourier_eq' (I₅ : ℝ²⁴ → ℂ) w]
  simp only [smul_eq_mul, I₅_apply,
    show ∀ x : ℝ²⁴, I₂₄₅' (‖x‖ ^ 2) = -2 * ∫ s in Ici (1 : ℝ), I₅.g (‖x‖ ^ 2) s from
      fun x ↦ by simpa only [neg_mul] using I₅.Complete_Change_of_Variables (r := ‖x‖ ^ 2),
    mul_assoc]
  let μs : Measure ℝ := (volume : Measure ℝ).restrict (Ici (1 : ℝ))
  let f : ℝ²⁴ → ℝ → ℂ := fun x s => permI5Kernel w (x, s)
  have hint : Integrable (Function.uncurry f) ((volume : Measure ℝ²⁴).prod μs) :=
    integrable_perm_I₅_kernel (w := w)
  have hmain :
      (∫ x : ℝ²⁴,
          cexp (↑(-2 * (π * ⟪x, w⟫)) * I) *
            (-2 * ∫ s in Ici (1 : ℝ), I₅.g (‖x‖ ^ 2) s)) =
        (-2 : ℂ) * ∫ s in Ici (1 : ℝ),
          (-I) * φ₂₄'' (I * s) * cexp (-π * (‖w‖ ^ 2) * s) := by
    have hrew : (fun x : ℝ²⁴ ↦
        cexp (↑(-2 * (π * ⟪x, w⟫)) * I) *
          (-2 * ∫ s in Ici (1 : ℝ), I₅.g (‖x‖ ^ 2) s)) =
        fun x : ℝ²⁴ ↦ (-2 : ℂ) * ∫ s in Ici (1 : ℝ), f x s := by
      funext x
      rw [show (∫ s in Ici (1 : ℝ), f x s) =
            ∫ s in Ici (1 : ℝ), cexp (↑(-2 * (π * ⟪x, w⟫)) * I) * I₅.g (‖x‖ ^ 2) s
          from integral_congr_ae <| .of_forall fun _ ↦ by simp [f, permI5Kernel, phase],
        mul_left_comm (cexp _) (-2 : ℂ) _, MeasureTheory.integral_const_mul]
    rw [congrArg (fun F : ℝ²⁴ → ℂ => ∫ x, F x) hrew, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_integral_swap (μ := (volume : Measure ℝ²⁴)) (ν := μs) (f := f) hint]
    refine congrArg ((-2 : ℂ) * ·) (integral_congr_ae <|
      (ae_restrict_iff' measurableSet_Ici).2 <| .of_forall fun s hs => ?_)
    have hs0 : 0 < s := lt_of_lt_of_le (by norm_num) hs
    simpa [f] using integral_permI5Kernel_x_eq w s hs0
  rw [hmain, show ((-2 : ℂ) * ∫ s in Ici (1 : ℝ),
            (-I) * φ₂₄'' (I * s) * cexp (-π * (‖w‖ ^ 2) * s)) =
          2 * ∫ s in Ici (1 : ℝ), I * φ₂₄'' (I * s) * cexp (-π * (‖w‖ ^ 2) * s) by
    rw [show (∫ s in Ici (1 : ℝ), (-I) * φ₂₄'' (I * s) * cexp (-π * (‖w‖ ^ 2) * s)) =
        -(∫ s in Ici (1 : ℝ), I * φ₂₄'' (I * s) * cexp (-π * (‖w‖ ^ 2) * s)) from by
      rw [← MeasureTheory.integral_neg]
      exact integral_congr_ae <| .of_forall fun _ ↦ by ring]
    ring]
  simp only [neg_mul, mul_comm, mul_neg, mul_assoc, I₂₄₆'_eq, ofReal_pow]

end

end a.Fourier

end MathlibExt.Geometry.SpherePacking.Dim24
