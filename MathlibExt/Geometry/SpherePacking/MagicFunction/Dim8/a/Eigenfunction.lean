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
`MathlibExt`; adapted the proofs to the current Mathlib API and replaced
helpers by Mathlib or ATLAS declarations;
then renamed, privatized and deduplicated declarations and cited the published sources by
statement number.
-/

module

public import MathlibExt.Geometry.SpherePacking.MagicFunction.Dim8.a.SpecialValues
public import MathlibExt.Geometry.SpherePacking.MagicFunction.Measure
public import MathlibExt.NumberTheory.ModularForms.Quasimodular.PhiTransform
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
public import MathlibExt.Geometry.SpherePacking.MagicFunction.WedgeSetContour
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import MathlibExt.Analysis.Distribution.RadialSchwartzCutoff
public import MathlibExt.Analysis.Distribution.SchwartzFourierEven
import Mathlib.Tactic.Ring.RingNF
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import MathlibExt.Analysis.SpecialFunctions.Gaussian.EvenDimFourier

/-!
# Fourier Permutations

We show that the Fourier transform permutes the integral pieces defining `a`, and deduce that `a`
is a Fourier eigenfunction. Also defines kernels (`I₅.g`, `permI5Phase`, `permI5Kernel`) used to
rewrite the Fourier transform of `I₅` as an iterated integral, bridges `intervalIntegral`
definitions to `curveIntegral` along straight segments, and defines the auxiliary Fourier-side
integrand `Φ₁_fourier`.

## Main statements
* `eig_a`

## References

* [Via] M. S. Viazovska, *The sphere packing problem in dimension 8*, Ann. of Math. (2) 185 (2017),
  no. 3, 991–1015, arXiv:1603.04246; equations and propositions are numbered as in the
  Annals version.
-/

open MathlibExt.Gaussian

namespace MathlibExt.Geometry.SpherePacking

open MathlibExt.ThetaConstants MathlibExt.Discriminant MathlibExt.Quasimodular
  MathlibExt.SerreDerivative MathlibExt.ImaginaryAxis MathlibExt.QSeries MathlibExt.SlashGenerators
  MathlibExt.Geometry.SpherePacking.Dim8

namespace MagicFunction.a.IntegralEstimates.I₅

open scoped Function UpperHalfPlane Real Complex
open MagicFunction.Parametrisations MagicFunction.a.RealIntegrals MagicFunction.a.RadialFunctions
  MagicFunction.PolyFourierCoeffBound MagicFunction.a.IntegralEstimates
open Complex Real Set MeasureTheory MeasureTheory.Measure Filter intervalIntegral
open SpherePacking.Integration.InvChangeOfVariables

noncomputable section Change_of_Variables

/-- For real $r$ and $s$, $g(r, s) = -i\,\varphi_0''(is)\, s^{-4}\, e^{-\pi r/s}$, the integrand of
`I₅'` after the substitution $t = 1/s$. Here `φ₀''` is $\varphi_0$ extended to $\mathbb{C}$ by $0$
outside $\mathbb{H}$, and at $s = 0$ Lean's conventions $0^{-4} = 0$ and $x/0 = 0$ apply. -/
@[expose] public def g : ℝ → ℝ → ℂ := fun r s ↦
  -I * φ₀'' (I * s) * (s ^ (-4 : ℤ)) * cexp (-π * r / s)

/-- Rewrite `I₅' r` as an integral of `g r` over `Ici 1` (up to the factor `-2`). -/
private theorem I₅'_eq_integral_Ici_one (r : ℝ) :
    I₅' r = -2 * ∫ s in Ici (1 : ℝ), g r s := by
  have hRecon : I₅' r = -2 * ∫ t in Ioc 0 1, |(-1 / t ^ 2)| • (g r (1 / t)) := by
    simp only [I₅'_eq_Ioc, g]
    congr 1
    refine setIntegral_congr_ae₀ nullMeasurableSet_Ioc (ae_of_all _ fun t ht ↦ ?_)
    simpa [mul_assoc, mul_left_comm, mul_comm] using
      I₃.inv_integrand_eq_integrand (t := t) ht.1 r (1 : ℂ)
  refine hRecon.trans ?_
  simpa using congrArg (fun z : ℂ ↦ (-2 : ℂ) * z)
    (integral_Ici_one_eq_integral_abs_deriv_smul (g := g r)).symm

end Change_of_Variables

end MagicFunction.a.IntegralEstimates.I₅

namespace MagicFunction.a.Fourier

noncomputable section

open scoped FourierTransform RealInnerProductSpace Topology
open MagicFunction.a.SchwartzIntegrals MagicFunction.FourierEigenfunctions SchwartzMap Filter
open MagicFunction.a.IntegralEstimates

local notation "ℝ⁸" => EuclideanSpace ℝ (Fin 8)

open MeasureTheory Set Complex Real

/-- The function $(x, s) \mapsto g(\lVert x \rVert^2, s)$, with $g$ = `I₅.g`, is continuous on
$\mathbb{R}^8 \times [1, \infty)$. -/
public lemma continuousOn_I₅_g :
    ContinuousOn (fun p : ℝ⁸ × ℝ ↦ I₅.g (‖p.1‖ ^ 2) p.2) (univ ×ˢ Ici (1 : ℝ)) := by
  have hφ' : ContinuousOn (fun p : ℝ⁸ × ℝ ↦ φ₀'' (I * (p.2 : ℂ))) (univ ×ˢ Ici (1 : ℝ)) :=
    MagicFunction.a.Schwartz.I1Decay.φ₀''_I_mul_continuousOn.comp continuousOn_snd mapsTo_snd_prod
  have hzpow' : ContinuousOn (fun p : ℝ⁸ × ℝ ↦ (p.2 : ℂ) ^ (-4 : ℤ)) (univ ×ˢ Ici (1 : ℝ)) :=
    MagicFunction.a.Schwartz.I1Decay.zpow_neg_four_continuousOn.comp continuousOn_snd
      mapsTo_snd_prod
  refine ((((continuousOn_const (c := (-I : ℂ))).mul hφ').mul hzpow').mul
      (show ContinuousOn (fun p : ℝ⁸ × ℝ ↦
          cexp ((-π : ℂ) * ((‖p.1‖ : ℂ) ^ 2) / (p.2 : ℂ))) (univ ×ˢ Ici (1 : ℝ)) from
        fun p hp ↦ by
          have hp2 : (p.2 : ℂ) ≠ 0 := mod_cast (zero_lt_one.trans_le (by simpa using hp)).ne'
          fun_prop (disch := exact hp2))).congr fun p _ ↦ ?_
  simp [I₅.g, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]

/-- For $w \in \mathbb{R}^8$, the phase $v \mapsto e^{-2\pi i \langle v, w \rangle}$ on
$\mathbb{R}^8$. -/
@[expose] public def permI5Phase (w : ℝ⁸) : ℝ⁸ → ℂ :=
  fun v ↦ cexp ((↑(-2 * (π * ⟪v, w⟫)) : ℂ) * I)

/-- For $w \in \mathbb{R}^8$, the kernel
$(x, s) \mapsto e^{-2\pi i \langle x, w \rangle}\, g(\lVert x \rVert^2, s)$ on
$\mathbb{R}^8 \times \mathbb{R}$, with $g$ = `I₅.g`; it rewrites the Fourier transform of `I₅` as an
iterated integral. -/
@[expose] public def permI5Kernel (w : ℝ⁸) : ℝ⁸ × ℝ → ℂ :=
  fun p ↦ permI5Phase w p.1 * I₅.g (‖p.1‖ ^ 2) p.2

/-- For $w \in \mathbb{R}^8$, `permI5Kernel w` is almost everywhere strongly measurable for the
product of Lebesgue measure on $\mathbb{R}^8$ and Lebesgue measure restricted to $[1, \infty)$. -/
public lemma aestronglyMeasurable_perm_I₅_kernel (w : ℝ⁸) :
    AEStronglyMeasurable
      (permI5Kernel w)
      ((volume : Measure ℝ⁸).prod ((volume : Measure ℝ).restrict (Ici (1 : ℝ)))) := by
  have hphase : Continuous fun p : ℝ⁸ × ℝ ↦ permI5Phase w p.1 := by unfold permI5Phase; fun_prop
  have hkernel : ContinuousOn (permI5Kernel w) (univ ×ˢ Ici (1 : ℝ)) := by
    exact hphase.continuousOn.fun_mul continuousOn_I₅_g
  have hμ : (volume : Measure ℝ⁸).prod ((volume : Measure ℝ).restrict (Ici (1 : ℝ))) =
      ((volume : Measure ℝ⁸).prod (volume : Measure ℝ)).restrict (univ ×ˢ Ici (1 : ℝ)) := by
    simpa [Measure.restrict_univ] using
      Measure.prod_restrict (μ := (volume : Measure ℝ⁸)) (ν := (volume : Measure ℝ))
        (s := univ) (t := Ici (1 : ℝ))
  simpa [hμ] using hkernel.aestronglyMeasurable (MeasurableSet.univ.prod measurableSet_Ici)

/-- For $x \in \mathbb{R}^8$, the Schwartz function `I₁` takes the value $I_1'(\lVert x \rVert^2)$
at $x$, where `RealIntegrals.I₁'` is the scalar contour integral. -/
public lemma I₁_apply (x : ℝ⁸) :
    (I₁ : ℝ⁸ → ℂ) x = MagicFunction.a.RealIntegrals.I₁' (‖x‖ ^ 2) := by simp [I₁]
/-- For $x \in \mathbb{R}^8$, the Schwartz function `I₂` takes the value $I_2'(\lVert x \rVert^2)$
at $x$, where `RealIntegrals.I₂'` is the scalar contour integral. -/
public lemma I₂_apply (x : ℝ⁸) :
    (I₂ : ℝ⁸ → ℂ) x = MagicFunction.a.RealIntegrals.I₂' (‖x‖ ^ 2) := by simp [I₂]
/-- For $x \in \mathbb{R}^8$, the Schwartz function `I₃` takes the value $I_3'(\lVert x \rVert^2)$
at $x$, where `RealIntegrals.I₃'` is the scalar contour integral. -/
public lemma I₃_apply (x : ℝ⁸) :
    (I₃ : ℝ⁸ → ℂ) x = MagicFunction.a.RealIntegrals.I₃' (‖x‖ ^ 2) := by simp [I₃]
/-- For $x \in \mathbb{R}^8$, the Schwartz function `I₄` takes the value $I_4'(\lVert x \rVert^2)$
at $x$, where `RealIntegrals.I₄'` is the scalar contour integral. -/
public lemma I₄_apply (x : ℝ⁸) :
    (I₄ : ℝ⁸ → ℂ) x = MagicFunction.a.RealIntegrals.I₄' (‖x‖ ^ 2) := by simp [I₄]
/-- For $x \in \mathbb{R}^8$, the Schwartz function `I₅` takes the value $I_5'(\lVert x \rVert^2)$
at $x$, where `RealIntegrals.I₅'` is the scalar contour integral. -/
public lemma I₅_apply (x : ℝ⁸) :
    (I₅ : ℝ⁸ → ℂ) x = MagicFunction.a.RealIntegrals.I₅' (‖x‖ ^ 2) := by simp [I₅]
/-- For $x \in \mathbb{R}^8$, the Schwartz function `I₆` takes the value $I_6'(\lVert x \rVert^2)$
at $x$, where `RealIntegrals.I₆'` is the scalar contour integral. -/
public lemma I₆_apply (x : ℝ⁸) :
    (I₆ : ℝ⁸ → ℂ) x = MagicFunction.a.RealIntegrals.I₆' (‖x‖ ^ 2) := by simp [I₆]

end
end MagicFunction.a.Fourier

namespace MagicFunction.a.Fourier

noncomputable section

open scoped FourierTransform RealInnerProductSpace Topology
open MagicFunction.a.SchwartzIntegrals MagicFunction.FourierEigenfunctions SchwartzMap Filter
open MathlibExt.RadialSchwartz SpherePacking.Integration
open MeasureTheory Set Complex Real MagicFunction.a.IntegralEstimates

local notation "ℝ⁸" => EuclideanSpace ℝ (Fin 8)

private lemma norm_permI5Kernel_le (w : ℝ⁸) (s : ℝ) (hs : 1 ≤ s) (x : ℝ⁸) :
    ‖permI5Kernel w (x, s)‖ ≤ ‖φ₀'' (I * (s : ℂ))‖ * rexp (-π * (‖x‖ ^ 2) / s) := by
  have hπ' : ‖cexp ((((π * (‖x‖ ^ 2)) : ℝ) : ℂ) * I)‖ = (1 : ℝ) :=
    norm_exp_ofReal_mul_I (π * (‖x‖ ^ 2))
  have hπ : ‖cexp (π * I * (‖x‖ ^ 2))‖ = (1 : ℝ) := by
    simpa [mul_assoc, mul_left_comm, mul_comm] using hπ'
  have hnormg : ‖I₅.g (‖x‖ ^ 2) s‖ = ‖I₃.g (‖x‖ ^ 2) s‖ := by
    rw [show I₃.g (‖x‖ ^ 2) s = I₅.g (‖x‖ ^ 2) s * cexp (π * I * (‖x‖ ^ 2)) from by
      simp [I₃.g, I₅.g, mul_assoc, mul_left_comm, mul_comm], norm_mul, hπ, mul_one]
  refine (show ‖permI5Kernel w (x, s)‖ = ‖I₅.g (‖x‖ ^ 2) s‖
    by simp [permI5Kernel, permI5Phase, norm_exp]).le.trans <| hnormg.le.trans <|
    I₃.norm_g_le (r := ‖x‖ ^ 2) s hs

lemma integral_norm_permI5Kernel_bound (w : ℝ⁸) (s : ℝ) (hs : 1 ≤ s) :
    (∫ x : ℝ⁸, ‖permI5Kernel w (x, s)‖) ≤ ‖φ₀'' (I * (s : ℂ))‖ * s ^ 4 := by
  have hs0 : 0 < s := lt_of_lt_of_le (by norm_num) hs
  calc (∫ x : ℝ⁸, ‖permI5Kernel w (x, s)‖)
      ≤ ∫ x : ℝ⁸, ‖φ₀'' (I * (s : ℂ))‖ * rexp (-π * (‖x‖ ^ 2) / s) :=
        MeasureTheory.integral_mono_of_nonneg (μ := (volume : Measure ℝ⁸))
          (.of_forall fun _ => norm_nonneg _)
          (by simpa [mul_assoc] using
            (integrable_gaussian_rexp_even (k := 4) s hs0).const_mul ‖φ₀'' (I * (s : ℂ))‖)
          (.of_forall (norm_permI5Kernel_le w s hs))
    _ = ‖φ₀'' (I * (s : ℂ))‖ * s ^ 4 := by
      rw [integral_const_mul,
        MathlibExt.Gaussian.integral_gaussian_rexp_even (k := 4) s hs0]

lemma integrable_integral_norm_permI5Kernel (w : ℝ⁸) :
    Integrable (fun s : ℝ ↦ ∫ x : ℝ⁸, ‖permI5Kernel w (x, s)‖) μIciOne := by
  have hmeas :
      AEStronglyMeasurable (fun s : ℝ ↦ ∫ x : ℝ⁸, ‖permI5Kernel w (x, s)‖) μIciOne := by
    simpa using ((by simpa [μIciOne] using aestronglyMeasurable_perm_I₅_kernel (w := w) :
      AEStronglyMeasurable (permI5Kernel w) ((volume : Measure ℝ⁸).prod μIciOne)
      ).norm.prod_swap.integral_prod_right'
        (μ := μIciOne) (ν := (volume : Measure ℝ⁸)))
  refine (show Integrable (fun s : ℝ ↦
        (MagicFunction.a.Schwartz.I1Decay.Cφ : ℝ) * s ^ 4 * rexp (-2 * π * s)) μIciOne by
      simpa [μIciOne, IntegrableOn, mul_assoc, mul_left_comm, mul_comm,
          show ∀ s : ℝ, (-(2 * π) * s) = (-2 * π * s) from fun s => by ring] using
        ((MathlibExt.RadialSchwartz.integrableOn_pow_mul_exp_neg_mul_Ici (n := 4) (b := (2 * π))
          (by positivity) : IntegrableOn (fun s : ℝ ↦ s ^ 4 * rexp (-(2 * π) * s))
            (Set.Ici (1 : ℝ)) volume)).const_mul
            (MagicFunction.a.Schwartz.I1Decay.Cφ : ℝ)).mono' hmeas <|
    (ae_restrict_iff' measurableSet_Ici).2 <| .of_forall fun s hs => ?_
  rw [Real.norm_of_nonneg (MeasureTheory.integral_nonneg fun _ => norm_nonneg _)]
  linarith [(integral_norm_permI5Kernel_bound w s hs).trans <|
    mul_le_mul_of_nonneg_right (MagicFunction.a.Schwartz.I1Decay.norm_φ₀''_le (s := s) hs)
      (pow_nonneg (le_trans (by norm_num) hs) 4)]

/-- For $w \in \mathbb{R}^8$, `permI5Kernel w` is integrable for the product of Lebesgue measure on
$\mathbb{R}^8$ and `μIciOne`, Lebesgue measure restricted to $[1, \infty)$. -/
public lemma integrable_perm_I₅_kernel (w : ℝ⁸) :
    Integrable (permI5Kernel w) ((volume : Measure ℝ⁸).prod μIciOne) :=
  (MeasureTheory.integrable_prod_iff' (ν := μIciOne)
    (by simpa [μIciOne] using aestronglyMeasurable_perm_I₅_kernel (w := w))).2
    ⟨(ae_restrict_iff' measurableSet_Ici).2 <| .of_forall fun s hs => by
      have hs0 : 0 < s := lt_of_lt_of_le (by norm_num) hs
      have hphase : Continuous fun x : ℝ⁸ => permI5Phase w x := by unfold permI5Phase; fun_prop
      have hg : Continuous fun x : ℝ⁸ => I₅.g (‖x‖ ^ 2) s := by
        simpa [continuousOn_univ, Function.comp_def] using continuousOn_I₅_g.comp
          (continuous_id.prodMk continuous_const).continuousOn
          (fun _ _ => ⟨Set.mem_univ _, hs⟩ :
            MapsTo (fun x : ℝ⁸ => (x, s)) (univ : Set ℝ⁸) (univ ×ˢ Ici (1 : ℝ)))
      exact (by simpa [mul_assoc] using
          (integrable_gaussian_rexp_even (k := 4) s hs0).const_mul ‖φ₀'' (I * (s : ℂ))‖ :
          Integrable (fun x : ℝ⁸ ↦ ‖φ₀'' (I * (s : ℂ))‖ * rexp (-π * (‖x‖ ^ 2) / s)) volume).mono'
        (hphase.fun_mul hg).aestronglyMeasurable
        (.of_forall (norm_permI5Kernel_le w s hs)),
      integrable_integral_norm_permI5Kernel w⟩

section Integral_Permutations

section PermI5

/-- Inner integral over `ℝ⁸` of `permI5Kernel w (·, s)` evaluates to a closed form. -/
private lemma integral_permI5Kernel_x_eq (w : ℝ⁸) (s : ℝ) (hs0 : 0 < s) :
    (∫ x : ℝ⁸, permI5Kernel w (x, s)) =
      (-I) * φ₀'' (I * s) * cexp (-π * (‖w‖ ^ 2) * s) := by
  have hfactor :
      (fun x : ℝ⁸ ↦ permI5Kernel w (x, s)) =
        fun x : ℝ⁸ ↦
          ((-I) * φ₀'' (I * s) * ((s : ℂ) ^ (-4 : ℤ))) *
            (cexp (↑(-2 * (π * ⟪x, w⟫)) * I) * cexp (-π * (‖x‖ ^ 2) / s)) := by
    funext x; simp [permI5Kernel, permI5Phase, I₅.g]; ac_rfl
  rw [congrArg (fun F : ℝ⁸ → ℂ => ∫ x, F x) hfactor,
    MeasureTheory.integral_const_mul,
    MathlibExt.Gaussian.integral_phase_gaussian_even (k := 4) (w := w) (s := s) hs0,
    ← mul_assoc, mul_assoc (-I * φ₀'' (I * ↑s)) _ _,
    (by simpa using zpow_neg_mul_zpow_self (a := (s : ℂ)) (n := (4 : ℤ)) (mod_cast hs0.ne') :
      ((s : ℂ) ^ (-4 : ℤ)) * (s ^ 4 : ℂ) = 1), mul_one]

/-- The Fourier transform
$\hat f(w) = \int_{\mathbb{R}^8} f(x)\, e^{-2\pi i \langle x, w \rangle}\,dx$ of Schwartz functions
on $\mathbb{R}^8$ maps `I₅` to `I₆`, the Schwartz functions $x \mapsto I_5'(\lVert x \rVert^2)$ and
$x \mapsto I_6'(\lVert x \rVert^2)$. -/
public theorem perm_I₅ : FourierTransform.fourierCLE ℂ (SchwartzMap ℝ⁸ ℂ) I₅ = I₆ := by
  ext w
  simp only [FourierTransform.fourierCLE_apply, I₆_apply]
  change 𝓕 (I₅ : ℝ⁸ → ℂ) w = _
  rw [fourier_eq' (I₅ : ℝ⁸ → ℂ) w]
  simp only [smul_eq_mul, I₅_apply,
    show ∀ x : ℝ⁸, MagicFunction.a.RealIntegrals.I₅' (‖x‖ ^ 2) =
        -2 * ∫ s in Ici (1 : ℝ), I₅.g (‖x‖ ^ 2) s from
      fun x ↦ by simpa only [neg_mul] using
        I₅.I₅'_eq_integral_Ici_one (r := ‖x‖ ^ 2),
    mul_assoc]
  let μs : Measure ℝ := (volume : Measure ℝ).restrict (Ici (1 : ℝ))
  let f : ℝ⁸ → ℝ → ℂ := fun x s => permI5Kernel w (x, s)
  have hint : Integrable (Function.uncurry f) ((volume : Measure ℝ⁸).prod μs) := by
    exact integrable_perm_I₅_kernel (w := w)
  have hmain :
      (∫ x : ℝ⁸,
          cexp (↑(-2 * (π * ⟪x, w⟫)) * I) *
            (-2 * ∫ s in Ici (1 : ℝ), I₅.g (‖x‖ ^ 2) s)) =
        (-2 : ℂ) * ∫ s in Ici (1 : ℝ),
          (-I) * φ₀'' (I * s) * cexp (-π * (‖w‖ ^ 2) * s) := by
    have hrew : (fun x : ℝ⁸ ↦
        cexp (↑(-2 * (π * ⟪x, w⟫)) * I) *
          (-2 * ∫ s in Ici (1 : ℝ), I₅.g (‖x‖ ^ 2) s)) =
        fun x : ℝ⁸ ↦ (-2 : ℂ) * ∫ s in Ici (1 : ℝ), f x s := by
      funext x
      rw [show (∫ s in Ici (1 : ℝ), f x s) =
            ∫ s in Ici (1 : ℝ), cexp (↑(-2 * (π * ⟪x, w⟫)) * I) * I₅.g (‖x‖ ^ 2) s
          from integral_congr_ae <| .of_forall fun _ ↦ by simp [f, permI5Kernel, permI5Phase],
        mul_left_comm (cexp _) (-2 : ℂ) _, MeasureTheory.integral_const_mul]
    rw [congrArg (fun F : ℝ⁸ → ℂ => ∫ x, F x) hrew, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_integral_swap (μ := (volume : Measure ℝ⁸)) (ν := μs) (f := f) hint]
    refine congrArg ((-2 : ℂ) * ·) (integral_congr_ae <|
      (ae_restrict_iff' measurableSet_Ici).2 <| .of_forall fun s hs => ?_)
    have hs0 : 0 < s := lt_of_lt_of_le (by norm_num) hs
    simpa [f] using integral_permI5Kernel_x_eq w s hs0
  rw [hmain, show ((-2 : ℂ) * ∫ s in Ici (1 : ℝ),
            (-I) * φ₀'' (I * s) * cexp (-π * (‖w‖ ^ 2) * s)) =
          2 * ∫ s in Ici (1 : ℝ), I * φ₀'' (I * s) * cexp (-π * (‖w‖ ^ 2) * s) by
    rw [show (∫ s in Ici (1 : ℝ), (-I) * φ₀'' (I * s) * cexp (-π * (‖w‖ ^ 2) * s)) =
        -(∫ s in Ici (1 : ℝ), I * φ₀'' (I * s) * cexp (-π * (‖w‖ ^ 2) * s)) from by
      rw [← MeasureTheory.integral_neg]
      exact integral_congr_ae <| .of_forall fun _ ↦ by ring]
    ring]
  simp only [neg_mul, mul_comm, mul_neg, mul_assoc,
    MagicFunction.a.RadialFunctions.I₆'_eq, ofReal_pow]

end PermI5
end Integral_Permutations

section Integral_Permutations

lemma φ₀''_inv_add_one_mul_sq' (w : ℂ) (hw : 0 < w.im) :
    φ₀'' (-1 / ((-1 / w) + 1)) * ((-1 / w) + 1) ^ 2 *
        (((Complex.I : ℂ) / (-1 / w)) ^ (4 : ℕ) * (w ^ (2 : ℕ))⁻¹) =
      φ₀'' (-1 / (w - 1)) * (w - 1) ^ 2 := by
  have hw0 : w ≠ 0 := fun h => absurd (show w.im = 0 by simp [h]) hw.ne'
  have hw' : 0 < (w - 1).im := by simpa using hw
  have hw1 : w - 1 ≠ 0 := fun h => absurd (show (w - 1).im = 0 by simp [h]) hw'.ne'
  have hzpos : 0 < (-1 / (w - 1)).im := by
    simpa [div_eq_mul_inv, sub_eq_add_neg, Complex.inv_im] using
      div_pos hw' (Complex.normSq_pos.2 hw1)
  have hbase : φ₀'' (-1 / ((-1 / w) + 1)) * ((-1 / w) + 1) ^ 2 * w ^ 2 =
      φ₀'' (-1 / (w - 1)) * (w - 1) ^ 2 := by
    rw [mul_assoc, show ((-1 / w + 1) ^ 2) * w ^ 2 = (w - 1) ^ 2 by field_simp [hw0]; ring,
      show (-1 / ((-1 / w) + 1) : ℂ) = (-1 / (w - 1)) - 1 by grind only,
      show φ₀'' ((-1 / (w - 1)) - 1) = φ₀'' (-1 / (w - 1)) by
        simpa using (MagicFunction.a.SpecialValues.φ₀''_add_one
          (z := -1 / (w - 1) - 1) (by simpa using hzpos)).symm]
  simpa [show ((Complex.I : ℂ) / (-1 / w)) ^ (4 : ℕ) * (w ^ (2 : ℕ))⁻¹ = w ^ (2 : ℕ) by
    field_simp; simp [Complex.I_pow_four]] using hbase

section CurveIntegral
open scoped Interval
open Complex MagicFunction.a.ComplexIntegrands SpherePacking.Contour
open MagicFunction.a.RealIntegrands (Φ₁_def Φ₂_def Φ₃_def Φ₄_def)

/-- Rewrite `I₁'` as a curve integral of `Φ₁'` along the segment `-1 → -1 + i`. -/
private lemma I₁'_eq_curveIntegral_segment (r : ℝ) :
    MagicFunction.a.RealIntegrals.I₁' r =
      (∫ᶜ z in Path.segment (-1 : ℂ) (-1 + Complex.I), scalarOneForm (Φ₁' r) z) := by
  rw [show (∫ᶜ z in Path.segment (-1 : ℂ) (-1 + Complex.I), scalarOneForm (Φ₁' r) z) =
      ∫ t in (0 : ℝ)..1, (scalarOneForm (Φ₁' r) (AffineMap.lineMap (-1 : ℂ) (-1 + Complex.I) t))
        ((-1 + Complex.I) - (-1 : ℂ)) from curveIntegral_segment _ _ _]
  exact intervalIntegral.integral_congr fun t ht => by
    rw [show ((AffineMap.lineMap (-1 : ℂ) (-1 + Complex.I)) t) = z₁line t from lineMap_z₁line t,
      ← z₁'_eq_z₁line t (by rwa [Set.uIcc_of_le zero_le_one] at ht)]
    simp [Φ₁_def, scalarOneForm_apply]

/-- Rewrite `I₂'` as a curve integral of `Φ₁'` along the segment `-1 + i → i`. -/
private lemma I₂'_eq_curveIntegral_segment (r : ℝ) :
    MagicFunction.a.RealIntegrals.I₂' r =
      (∫ᶜ z in Path.segment ((-1 : ℂ) + Complex.I) Complex.I, scalarOneForm (Φ₁' r) z) := by
  rw [show (∫ᶜ z in Path.segment ((-1 : ℂ) + Complex.I) Complex.I, scalarOneForm (Φ₁' r) z) =
      ∫ t in (0 : ℝ)..1,
        (scalarOneForm (Φ₁' r) (AffineMap.lineMap ((-1 : ℂ) + Complex.I) Complex.I t))
          (Complex.I - ((-1 : ℂ) + Complex.I)) from curveIntegral_segment _ _ _]
  exact intervalIntegral.integral_congr fun t ht => by
    rw [show ((AffineMap.lineMap ((-1 : ℂ) + Complex.I) Complex.I) t) = z₂line t from
      lineMap_z₂line t, ← z₂'_eq_z₂line t (by rwa [Set.uIcc_of_le zero_le_one] at ht)]
    simp [Φ₂_def, scalarOneForm_apply, Φ₂']

/-- `I₃' + I₄'` as a sum of curve integrals of `Φ₃'` along `1 → 1 + i` and `1 + i → i`. -/
private lemma I₃'_add_I₄'_eq_curveIntegral_segments (r : ℝ) :
    MagicFunction.a.RealIntegrals.I₃' r + MagicFunction.a.RealIntegrals.I₄' r =
      (∫ᶜ z in Path.segment (1 : ℂ) ((1 : ℂ) + Complex.I), scalarOneForm (Φ₃' r) z) +
        ∫ᶜ z in Path.segment ((1 : ℂ) + Complex.I) Complex.I, scalarOneForm (Φ₃' r) z := by
  rw [show (∫ᶜ z in Path.segment (1 : ℂ) ((1 : ℂ) + Complex.I), scalarOneForm (Φ₃' r) z) =
      ∫ t in (0 : ℝ)..1,
        (scalarOneForm (Φ₃' r) (AffineMap.lineMap (1 : ℂ) ((1 : ℂ) + Complex.I) t))
          ((1 + Complex.I) - (1 : ℂ)) from curveIntegral_segment _ _ _,
    show (∫ᶜ z in Path.segment ((1 : ℂ) + Complex.I) Complex.I, scalarOneForm (Φ₃' r) z) =
      ∫ t in (0 : ℝ)..1,
        (scalarOneForm (Φ₃' r) (AffineMap.lineMap ((1 : ℂ) + Complex.I) Complex.I t))
          (Complex.I - ((1 : ℂ) + Complex.I)) from curveIntegral_segment _ _ _]
  refine congr_arg₂ _ (intervalIntegral.integral_congr fun t ht => ?_)
    (intervalIntegral.integral_congr fun t ht => ?_)
  · rw [show ((AffineMap.lineMap (1 : ℂ) (1 + Complex.I)) t) = Parametrisations.z₃' t from
      lineMap_z₃_eq_z₃' t (by rwa [Set.uIcc_of_le zero_le_one] at ht)]
    simp [Φ₃_def, scalarOneForm_apply]
  · rw [show ((AffineMap.lineMap ((1 : ℂ) + Complex.I) Complex.I) t) = Parametrisations.z₄' t from
      lineMap_z₄_eq_z₄' t (by rwa [Set.uIcc_of_le zero_le_one] at ht)]
    simp [Φ₄_def, scalarOneForm_apply, Φ₄']

/-- The Fourier-side counterpart of the integrand `Φ₁'`: for real $r$ and $z \in \mathbb{C}$,

$$\Phi_1^{\mathcal{F}}(r, z) = \varphi_0''\big(-1/(z + 1)\big)\,(z + 1)^2
  \cdot (i/z)^4\, e^{\pi i r \cdot (-1/z)},$$

where `φ₀''` is $\varphi_0$ extended to $\mathbb{C}$ by $0$ outside $\mathbb{H}$, and Lean's
$x/0 = 0$ applies at $z = 0$ and $z = -1$. -/
@[expose] public def Φ₁_fourier (r : ℝ) (z : ℂ) : ℂ :=
  φ₀'' (-1 / (z + 1)) * (z + 1) ^ 2 *
    (((Complex.I : ℂ) / z) ^ (4 : ℕ)) *
      cexp ((Real.pi : ℂ) * Complex.I * (r : ℂ) * (-1 / z))

/-- For real $r$ and $z \in \mathbb{C}$ with $\operatorname{Im} z > 0$,
$\Phi_1^{\mathcal{F}}(r, z) = m'(z)\, \Phi_3'(r, m(z))$, where $\Phi_1^{\mathcal{F}}$ =
`Φ₁_fourier`, $m(z) = -1/z$ (`mobiusInv`) and
$\Phi_3'(r, w) = \varphi_0''\big(-1/(w - 1)\big)\,(w - 1)^2\, e^{\pi i r w}$ (`Φ₃'`). -/
public lemma Φ₁_fourier_eq_deriv_mobiusInv_mul_Φ₃' (r : ℝ) (z : ℂ) (hz : 0 < z.im) :
    Φ₁_fourier r z = (deriv SpherePacking.mobiusInv z) * Φ₃' r (SpherePacking.mobiusInv z) := by
  have hz0 : z ≠ 0 := fun h => absurd (show z.im = 0 by simp [h]) hz.ne'
  have hz2 : z ^ (2 : ℕ) ≠ 0 := pow_ne_zero 2 hz0
  have hφ :=
    φ₀''_inv_add_one_mul_sq' (w := -1 / z) (by
      rw [neg_div, one_div, ← inv_neg]; exact UpperHalfPlane.im_inv_neg_coe_pos ⟨_, hz⟩)
  have hrew : (-1 / (-1 / z) : ℂ) = z := by field_simp
  have h₁ : Φ₁_fourier r z = (1 / z ^ (2 : ℕ)) * Φ₃' r (-1 / z) := by
    have key : φ₀'' (-1 / (z + 1)) * (z + 1) ^ 2 * (((Complex.I : ℂ) / z) ^ (4 : ℕ)) =
        (1 / z ^ (2 : ℕ)) * (φ₀'' (-1 / ((-1 / z) - 1)) * ((-1 / z) - 1) ^ 2) := by grind only
    rw [Φ₁_fourier, key, Φ₃']
    ring
  simpa [SpherePacking.mobiusInv, SpherePacking.deriv_mobiusInv (z := z), div_eq_mul_inv, mul_assoc,
    mul_left_comm, mul_comm] using h₁

end CurveIntegral

end Integral_Permutations

end
end MagicFunction.a.Fourier

namespace MagicFunction.a.Fourier

noncomputable section

open scoped FourierTransform RealInnerProductSpace Topology
open MagicFunction.a.SchwartzIntegrals MagicFunction.FourierEigenfunctions SchwartzMap Filter

open MeasureTheory Set Complex Real SpherePacking.Integration SpherePacking.Contour
  MagicFunction.a.ComplexIntegrands
open scoped Interval

/-! ## Kernels and measurability -/

/-- For $w \in \mathbb{R}^8$, the kernel
$(x, t) \mapsto e^{-2\pi i \langle x, w \rangle}\, i\, \Phi_1'(\lVert x \rVert^2, -1 + it)$ on
$\mathbb{R}^8 \times \mathbb{R}$, where
$\Phi_1'(r, z) = \varphi_0''\big(-1/(z + 1)\big)\,(z + 1)^2\, e^{\pi i r z}$ (`Φ₁'`) and $-1 + it$
is `z₁line t`; it rewrites the Fourier transform of `I₁` as an integral over $x$ and $t$. -/
@[expose] public def permI1Kernel (w : EuclideanSpace ℝ (Fin 8)) :
    (EuclideanSpace ℝ (Fin 8)) × ℝ → ℂ := fun p =>
  cexp (↑(-2 * (π * ⟪p.1, w⟫)) * I) * ((I : ℂ) * Φ₁' (‖p.1‖ ^ 2) (z₁line p.2))

/-- For $w \in \mathbb{R}^8$, the kernel
$(x, t) \mapsto e^{-2\pi i \langle x, w \rangle}\, \Phi_1'(\lVert x \rVert^2, -1 + t + i)$ on
$\mathbb{R}^8 \times \mathbb{R}$, where
$\Phi_1'(r, z) = \varphi_0''\big(-1/(z + 1)\big)\,(z + 1)^2\, e^{\pi i r z}$ (`Φ₁'`) and
$-1 + t + i$ is `z₂line t`; it rewrites the Fourier transform of `I₂` as an integral over $x$ and
$t$. -/
@[expose] public def permI2Kernel (w : EuclideanSpace ℝ (Fin 8)) :
    (EuclideanSpace ℝ (Fin 8)) × ℝ → ℂ := fun p =>
  cexp (↑(-2 * (π * ⟪p.1, w⟫)) * I) * Φ₁' (‖p.1‖ ^ 2) (z₂line p.2)

/-- Continuity of `(x, t) ↦ Φ₁'(‖x‖², z t)` at points where `(z p.2 + 1).im > 0`. -/
private lemma continuousAt_Φ₁'_comp {z : ℝ → ℂ} (hz : Continuous z)
    {p : (EuclideanSpace ℝ (Fin 8)) × ℝ} (hpos : 0 < (z p.2 + 1).im) :
    ContinuousAt (fun q : (EuclideanSpace ℝ (Fin 8)) × ℝ =>
      Φ₁' (‖q.1‖ ^ 2) (z q.2)) p := by
  have hφterm : ContinuousAt
      (fun q : (EuclideanSpace ℝ (Fin 8)) × ℝ => φ₀'' ((-1 : ℂ) / (z q.2 + 1))) p := by
    have hcont : ContinuousAt (fun s : ℝ => φ₀'' ((-1 : ℂ) / (z s + 1))) p.2 := by
      have hden : z p.2 + 1 ≠ 0 := fun h => hpos.ne' (by simp [h])
      have hmem : (-1 : ℂ) / (z p.2 + 1) ∈ UpperHalfPlane.upperHalfPlaneSet := by
        simpa [UpperHalfPlane.upperHalfPlaneSet] using
          (show 0 < ((-1 : ℂ) / (z p.2 + 1)).im by
            rw [neg_div, one_div, ← inv_neg]; exact UpperHalfPlane.im_inv_neg_coe_pos ⟨_, hpos⟩)
      have hφ : ContinuousAt (fun w : ℂ => φ₀'' w) ((-1 : ℂ) / (z p.2 + 1)) :=
        (φ₀''_holo.differentiableAt
          (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hmem)).continuousAt
      exact ContinuousAt.comp (f := fun s : ℝ => (-1 : ℂ) / (z s + 1)) hφ
        (continuousAt_const.div ((hz.continuousAt).add continuousAt_const) (by simpa using hden))
    simpa [Function.comp_def] using hcont.comp continuousAt_snd
  have hz_pt : ContinuousAt (fun q : (EuclideanSpace ℝ (Fin 8)) × ℝ => z q.2) p :=
    hz.continuousAt.comp continuousAt_snd
  have hpow : ContinuousAt
      (fun q : (EuclideanSpace ℝ (Fin 8)) × ℝ => (z q.2 + 1) ^ (2 : ℕ)) p := by fun_prop
  have hexp : ContinuousAt
      (fun q : (EuclideanSpace ℝ (Fin 8)) × ℝ =>
        cexp ((π : ℂ) * I * ((‖q.1‖ ^ 2 : ℝ) : ℂ) * z q.2)) p := by fun_prop
  dsimp [Φ₁']
  exact (hφterm.mul hpow).mul hexp

/-- Measurability for the restricted product measure via continuity on `univ ×ˢ Ioc 0 1`. -/
private lemma aestronglyMeasurable_of_continuousOn_univ_prod_Ioc01
    {f : (EuclideanSpace ℝ (Fin 8)) × ℝ → ℂ}
    (hcont : ContinuousOn f (univ ×ˢ Ioc (0 : ℝ) 1)) :
    AEStronglyMeasurable f ((volume : Measure (EuclideanSpace ℝ (Fin 8))).prod μIoc01) := by
  have hμ : ((volume : Measure (EuclideanSpace ℝ (Fin 8))).prod μIoc01) =
      (((volume : Measure (EuclideanSpace ℝ (Fin 8))).prod (volume : Measure ℝ)).restrict
        (univ ×ˢ Ioc (0 : ℝ) 1)) := by
    simpa using prod_muIoc01_eq_restrict (μ := (volume : Measure (EuclideanSpace ℝ (Fin 8))))
  simpa [hμ] using hcont.aestronglyMeasurable (MeasurableSet.univ.prod measurableSet_Ioc)

/-- For $w \in \mathbb{R}^8$, `permI1Kernel w` is almost everywhere strongly measurable for the
product of Lebesgue measure on $\mathbb{R}^8$ and `μIoc01`, Lebesgue measure restricted to $(0, 1]$.
-/
public lemma permI1Kernel_measurable (w : EuclideanSpace ℝ (Fin 8)) :
    AEStronglyMeasurable (permI1Kernel w)
      ((volume : Measure (EuclideanSpace ℝ (Fin 8))).prod (μIoc01)) := by
  refine aestronglyMeasurable_of_continuousOn_univ_prod_Ioc01 fun p hp => ?_
  have hpos : 0 < (z₁line p.2 + 1).im := by simpa using ((Set.mem_prod.mp hp).2).1
  have hphase : ContinuousAt (fun q : (EuclideanSpace ℝ (Fin 8)) × ℝ =>
      cexp (↑(-2 * (π * ⟪q.1, w⟫)) * I)) p := by fun_prop
  exact (hphase.mul (continuousAt_const.mul
    (continuousAt_Φ₁'_comp continuous_z₁line hpos))).continuousWithinAt

/-- For $w \in \mathbb{R}^8$, `permI2Kernel w` is almost everywhere strongly measurable for the
product of Lebesgue measure on $\mathbb{R}^8$ and `μIoc01`, Lebesgue measure restricted to $(0, 1]$.
-/
public lemma permI2Kernel_measurable (w : EuclideanSpace ℝ (Fin 8)) :
    AEStronglyMeasurable (permI2Kernel w)
      ((volume : Measure (EuclideanSpace ℝ (Fin 8))).prod (μIoc01)) := by
  refine aestronglyMeasurable_of_continuousOn_univ_prod_Ioc01 fun p _ => ?_
  have hphase : ContinuousAt (fun q : (EuclideanSpace ℝ (Fin 8)) × ℝ =>
      cexp (↑(-2 * (π * ⟪q.1, w⟫)) * I)) p := by fun_prop
  exact (hphase.mul (continuousAt_Φ₁'_comp continuous_z₂line (by simp))).continuousWithinAt

end

end MagicFunction.a.Fourier

namespace MagicFunction.a.Fourier

noncomputable section

open scoped RealInnerProductSpace
open scoped FourierTransform Topology
open MagicFunction.a.SchwartzIntegrals MagicFunction.FourierEigenfunctions SchwartzMap Filter

section Integral_Permutations

local notation "ℝ⁸" => EuclideanSpace ℝ (Fin 8)

section PermI12Fourier_Integrable

open MeasureTheory Set Complex Real
open MathlibExt.RadialSchwartz SpherePacking.Contour
    SpherePacking.Integration
open MagicFunction.a.ComplexIntegrands

/-- For $w \in \mathbb{R}^8$ and almost every $t \in (0, 1]$ (for `μIoc01`, Lebesgue measure
restricted to $(0, 1]$), the function $x \mapsto$ `permI2Kernel w (x, t)` is integrable on
$\mathbb{R}^8$. -/
public lemma ae_integrable_permI2Kernel_slice (w : ℝ⁸) :
    (∀ᵐ t : ℝ ∂μIoc01, Integrable (fun x : ℝ⁸ ↦ permI2Kernel w (x, t)) (volume : Measure ℝ⁸)) :=
  (ae_restrict_iff' measurableSet_Ioc).2 <| .of_forall fun t _ => by
    have hz : 0 < (z₂line t).im := by simp
    let phase : ℝ⁸ → ℂ := fun x : ℝ⁸ ↦ cexp (↑(-2 * (π * ⟪x, w⟫)) * I)
    let g : ℝ⁸ → ℂ := fun x : ℝ⁸ ↦ Φ₁' (‖x‖ ^ 2) (z₂line t)
    have hg : Integrable g (volume : Measure ℝ⁸) := by
      have hc : Integrable (fun x : ℝ⁸ ↦
          (φ₀'' (-1 / (z₂line t + 1)) * (z₂line t + 1) ^ 2) *
            cexp ((π : ℂ) * I * (‖x‖ ^ 2 : ℝ) * z₂line t)) (volume : Measure ℝ⁸) :=
        (integrable_gaussian_cexp_pi_mul_I_mul (z := z₂line t) hz).const_mul _
      simpa [g, Φ₁'] using hc
    have hprod : Integrable (fun x : ℝ⁸ ↦ phase x * g x) (volume : Measure ℝ⁸) :=
      hg.bdd_mul (c := (1 : ℝ))
        (by simpa [phase] using
          (by fun_prop :
            AEStronglyMeasurable (fun x : ℝ⁸ ↦ cexp (↑(-2 * (π * ⟪x, w⟫)) * I)) volume))
        (by simpa [phase] using
          (Filter.Eventually.of_forall fun x ↦
            (Complex.norm_exp_ofReal_mul_I (-2 * (π * ⟪x, w⟫))).le :
          ∀ᵐ x : ℝ⁸ ∂volume, ‖cexp (↑(-2 * (π * ⟪x, w⟫)) * I)‖ ≤ 1))
    simpa [phase, g, permI2Kernel, permI5Phase, mul_assoc] using hprod

lemma integral_norm_permI1Kernel_bound (w : ℝ⁸) (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) :
    (∫ x : ℝ⁸, ‖permI1Kernel w (x, t)‖) ≤ ‖φ₀'' ((I : ℂ) / t)‖ * (1 / t ^ 2) := by
  have ht0 : 0 < t := ht.1
  have harg : (-1 / (z₁line t + 1) : ℂ) = (I : ℂ) / t := by
    simpa [z₁line_add_one] using show (-1 / ((I : ℂ) * (t : ℂ)) : ℂ) = (I : ℂ) / t by
      field_simp [ht0.ne']; simp [Complex.I_sq]
  have hexp (x : ℝ⁸) : ‖cexp (Real.pi * I * (‖x‖ ^ 2) * (z₁line t : ℂ))‖ =
      rexp (-(Real.pi * (t * (‖x‖ ^ 2)))) := by
    rw [show ‖cexp (Real.pi * I * (‖x‖ ^ 2) * (z₁line t : ℂ))‖ =
        rexp (-Real.pi * (‖x‖ ^ 2) * t) from by
      simpa [z₁line_im, mul_assoc, mul_left_comm, mul_comm] using
        norm_cexp_pi_mul_I_mul_sq (z := z₁line t) (x := x)]; ring_nf
  have hnorm (x : ℝ⁸) :
      ‖permI1Kernel w (x, t)‖ =
        ‖φ₀'' ((I : ℂ) / t)‖ * t ^ 2 * rexp (-(Real.pi * (t * (‖x‖ ^ 2)))) := calc
    ‖permI1Kernel w (x, t)‖
        = ‖cexp (↑(-2 * (π * ⟪x, w⟫)) * I)‖ *
            ‖(I : ℂ) * Φ₁' (‖x‖ ^ 2) (z₁line t)‖ := by simp [permI1Kernel, mul_assoc]
      _ = ‖Φ₁' (‖x‖ ^ 2) (z₁line t)‖ := by simp [show ‖cexp (-(2 * (↑π * ↑⟪x, w⟫) * I))‖ = (1 : ℝ)
            from by simpa [mul_assoc, mul_left_comm, mul_comm] using
              Complex.norm_exp_ofReal_mul_I (-2 * (π * ⟪x, w⟫))]
      _ = ‖φ₀'' (-1 / (z₁line t + 1))‖ * ‖(z₁line t + 1) ^ 2‖ *
            ‖cexp (Real.pi * I * (‖x‖ ^ 2) * (z₁line t : ℂ))‖ := by simp [Φ₁', mul_assoc]
      _ = ‖φ₀'' ((I : ℂ) / t)‖ * t ^ 2 * rexp (-(Real.pi * (t * (‖x‖ ^ 2)))) := by
            rw [harg, show ‖(z₁line t + 1) ^ 2‖ = t ^ 2 by simp, hexp x]
  refine le_of_eq ?_
  rw [show (fun x : ℝ⁸ => ‖permI1Kernel w (x, t)‖) =
        fun x : ℝ⁸ => ‖φ₀'' ((I : ℂ) / t)‖ * t ^ 2 * rexp (-(Real.pi * (t * (‖x‖ ^ 2)))) from
      funext hnorm, integral_const_mul,
    show (∫ x : ℝ⁸, rexp (-(Real.pi * (t * (‖x‖ ^ 2))))) = (1 / t) ^ (4 : ℕ) from by
      simpa [mul_assoc, mul_left_comm, mul_comm] using
        (by simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
          MathlibExt.Gaussian.integral_gaussian_rexp_even (k := 4) (s := 1 / t)
              (one_div_pos.2 ht0) :
        (∫ x : ℝ⁸, rexp (-Real.pi * t * (‖x‖ ^ 2))) = (1 / t) ^ (4 : ℕ))]
  field_simp

lemma integrable_integral_norm_permI1Kernel (w : ℝ⁸) :
    Integrable (fun t : ℝ ↦ ∫ x : ℝ⁸, ‖permI1Kernel w (x, t)‖) μIoc01 := by
  obtain ⟨C₀, _, hC₀⟩ := MagicFunction.PolyFourierCoeffBound.norm_φ₀_le
  have hmajor :
      Integrable (fun t : ℝ ↦ (C₀ : ℝ) * (1 / t ^ 2) * rexp (-(2 * π) / t)) μIoc01 := by
    simpa [μIoc01, IntegrableOn, mul_assoc, mul_left_comm, mul_comm] using
      ((show IntegrableOn (fun t : ℝ ↦ (1 / t ^ 2) * rexp (-(2 * π) / t)) (Ioc (0 : ℝ) 1) volume by
        simpa [div_eq_mul_inv] using
          integrableOn_one_div_sq_mul_exp_neg_div (c := (2 * π)) (by positivity)).const_mul C₀)
  refine Integrable.mono' hmajor (by
    simpa using ((permI1Kernel_measurable w).norm.prod_swap.integral_prod_right'
      (μ := μIoc01) (ν := (volume : Measure ℝ⁸)))) ?_
  refine (ae_restrict_iff' measurableSet_Ioc).2 <| .of_forall fun t ht => ?_
  have ht0 : 0 < t := ht.1
  have hzpos : 0 < ((I : ℂ) / t).im := by
    simpa [show ((I : ℂ) / t).im = t⁻¹ by norm_num] using inv_pos.2 ht0
  let z : UpperHalfPlane := ⟨(I : ℂ) / t, hzpos⟩
  have hz_im : z.im = t⁻¹ := by simp [z, UpperHalfPlane.im]
  have hφ_bound : ‖φ₀'' ((I : ℂ) / t)‖ ≤ (C₀ : ℝ) * rexp (-(2 * π) / t) := by
    simpa [show φ₀ z = φ₀'' ((I : ℂ) / t) from by
        simpa [z] using (φ₀''_def (z := (I : ℂ) / t) hzpos).symm,
      show rexp (-(2 * π * z.im)) = rexp (-(2 * π) / t) by
        rw [hz_im]; congr 1; simp [div_eq_mul_inv, mul_assoc]] using
      hC₀ z (by rw [hz_im]
                exact lt_of_lt_of_le (by norm_num) (one_le_inv_iff₀.2 ⟨ht0, ht.2⟩))
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  simpa [mul_assoc, mul_left_comm, mul_comm] using
    (integral_norm_permI1Kernel_bound (w := w) (t := t) ht).trans
      (mul_le_mul_of_nonneg_right hφ_bound (by positivity))

/-- For $w \in \mathbb{R}^8$, `permI1Kernel w` is integrable for the product of Lebesgue measure on
$\mathbb{R}^8$ and `μIoc01`, Lebesgue measure restricted to $(0, 1]$. -/
public lemma integrable_perm_I₁_kernel (w : ℝ⁸) :
    Integrable (permI1Kernel w) ((volume : Measure ℝ⁸).prod μIoc01) :=
  (integrable_prod_iff' (μ := (volume : Measure ℝ⁸)) (ν := μIoc01) (permI1Kernel_measurable w)).2
    ⟨(ae_restrict_iff' measurableSet_Ioc).2 <| .of_forall fun t ht => by
      have hz : 0 < (z₁line t).im := by simpa using z₁line_im_pos_Ioc (t := t) ht
      let phase : ℝ⁸ → ℂ := fun x : ℝ⁸ ↦ cexp (↑(-2 * (π * ⟪x, w⟫)) * I)
      let g : ℝ⁸ → ℂ := fun x : ℝ⁸ ↦ (I : ℂ) * Φ₁' (‖x‖ ^ 2) (z₁line t)
      have hg : Integrable g (volume : Measure ℝ⁸) := by
        have hc : Integrable (fun x : ℝ⁸ ↦
            ((I : ℂ) * (φ₀'' (-1 / (z₁line t + 1)) * (z₁line t + 1) ^ 2)) *
              cexp ((π : ℂ) * I * (‖x‖ ^ 2 : ℝ) * z₁line t)) (volume : Measure ℝ⁸) :=
          (integrable_gaussian_cexp_pi_mul_I_mul (z := z₁line t) hz).const_mul _
        simpa [g, Φ₁', mul_assoc] using hc
      have hprod : Integrable (fun x : ℝ⁸ ↦ phase x * g x) (volume : Measure ℝ⁸) :=
        hg.bdd_mul (c := (1 : ℝ))
          (by simpa [phase] using
          (by fun_prop :
            AEStronglyMeasurable (fun x : ℝ⁸ ↦ cexp (↑(-2 * (π * ⟪x, w⟫)) * I)) volume))
          (by simpa [phase] using
          (Filter.Eventually.of_forall fun x ↦
            (Complex.norm_exp_ofReal_mul_I (-2 * (π * ⟪x, w⟫))).le :
          ∀ᵐ x : ℝ⁸ ∂volume, ‖cexp (↑(-2 * (π * ⟪x, w⟫)) * I)‖ ≤ 1))
      simpa [phase, g, permI1Kernel, permI5Phase, mul_assoc] using hprod,
      integrable_integral_norm_permI1Kernel w⟩

end PermI12Fourier_Integrable

open MeasureTheory Set Complex Real SpherePacking.Integration SpherePacking.Contour
  MathlibExt.RadialSchwartz
open MagicFunction.a.RealIntegrals MagicFunction.a.ComplexIntegrands
open scoped Interval RealInnerProductSpace

/-- For $w \in \mathbb{R}^8$ and $t \in (0, 1]$, the integral over $x \in \mathbb{R}^8$ of
`permI1Kernel w (x, t)` is $i\, \Phi_1^{\mathcal{F}}(\lVert w \rVert^2, -1 + it)$, where
$\Phi_1^{\mathcal{F}}$ = `Φ₁_fourier`. -/
public lemma integral_permI1Kernel_x (w : ℝ⁸) (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) :
    (∫ x : ℝ⁸, permI1Kernel w (x, t)) =
      (I : ℂ) * Φ₁_fourier (‖w‖ ^ 2) (z₁line t) := by
  let c : ℂ := (I : ℂ) * (φ₀'' (-1 / (z₁line t + 1)) * (z₁line t + 1) ^ 2)
  have hfactor : (fun x : ℝ⁸ => permI1Kernel w (x, t)) = fun x : ℝ⁸ =>
      c * (cexp (↑(-2 * (π * ⟪x, w⟫)) * I) *
        cexp ((π : ℂ) * I * ((‖x‖ ^ 2 : ℝ) : ℂ) * z₁line t)) := by
    funext x; dsimp [permI1Kernel, MagicFunction.a.ComplexIntegrands.Φ₁', c]; ac_rfl
  calc
    (∫ x : ℝ⁸, permI1Kernel w (x, t)) =
        c * ((((I : ℂ) / (z₁line t)) ^ (4 : ℕ)) *
          cexp ((π : ℂ) * I * (‖w‖ ^ 2 : ℝ) * (-1 / z₁line t))) := by
      simpa [hfactor] using
        (MeasureTheory.integral_const_mul c _).trans (congrArg (c * ·)
          (integral_phase_gaussian_pi_mul_I_mul_even (k := 4)
            (w := w) (z := z₁line t) (z₁line_im_pos_Ioc ht)))
    _ = (I : ℂ) * Φ₁_fourier (‖w‖ ^ 2) (z₁line t) := by
      simp only [c, Φ₁_fourier]; ring

/-- For $w \in \mathbb{R}^8$ and real $t$, the integral over $x \in \mathbb{R}^8$ of
`permI2Kernel w (x, t)` is $\Phi_1^{\mathcal{F}}(\lVert w \rVert^2, -1 + t + i)$, where
$\Phi_1^{\mathcal{F}}$ = `Φ₁_fourier`. -/
public lemma integral_permI2Kernel_x (w : ℝ⁸) (t : ℝ) :
    (∫ x : ℝ⁸, permI2Kernel w (x, t)) =
      Φ₁_fourier (‖w‖ ^ 2) (z₂line t) := by
  have hz : 0 < (z₂line t).im := by simp
  let c : ℂ := φ₀'' (-1 / (z₂line t + 1)) * (z₂line t + 1) ^ 2
  have hfactor : (fun x : ℝ⁸ => permI2Kernel w (x, t)) = fun x : ℝ⁸ =>
      c * (cexp (↑(-2 * (π * ⟪x, w⟫)) * I) *
        cexp ((π : ℂ) * I * ((‖x‖ ^ 2 : ℝ) : ℂ) * z₂line t)) := by
    funext x; dsimp [permI2Kernel, MagicFunction.a.ComplexIntegrands.Φ₁', c]; ac_rfl
  calc
    (∫ x : ℝ⁸, permI2Kernel w (x, t)) =
        c * ((((I : ℂ) / (z₂line t)) ^ (4 : ℕ)) *
          cexp ((π : ℂ) * I * (‖w‖ ^ 2 : ℝ) * (-1 / z₂line t))) := by
      simpa [hfactor] using
        (MeasureTheory.integral_const_mul c _).trans (congrArg (c * ·)
          (integral_phase_gaussian_pi_mul_I_mul_even (k := 4) (w := w) (z := z₂line t) hz))
    _ = Φ₁_fourier (‖w‖ ^ 2) (z₂line t) := by
      simp only [c, Φ₁_fourier]; ring

open MathlibExt.RadialSchwartz

lemma integral_norm_permI2Kernel_bound (w : ℝ⁸) (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) :
    (∫ x : ℝ⁸, ‖permI2Kernel w (x, t)‖) ≤ (2 : ℝ) * ‖φ₀'' (-1 / (z₂line t + 1))‖ := by
  have hpow : ‖(z₂line t + 1) ^ 2‖ ≤ (2 : ℝ) := by
    have ht_sq : t ^ 2 ≤ 1 := by nlinarith [ht.1.le, ht.2]
    calc
      ‖(z₂line t + 1) ^ 2‖ = ‖(z₂line t + 1)‖ ^ 2 := by simp [norm_pow]
      _ = Complex.normSq (z₂line t + 1) := by simp [Complex.sq_norm]
      _ = Complex.normSq ((t : ℂ) + I) := congrArg Complex.normSq (z₂line_add_one (t := t))
      _ = t ^ 2 + 1 := by simpa [mul_comm] using (Complex.normSq_add_mul_I t (1 : ℝ))
      _ ≤ 2 := by linarith
  have hexp (x : ℝ⁸) :
      ‖cexp (Real.pi * I * (‖x‖ ^ 2) * (z₂line t : ℂ))‖ = rexp (-(Real.pi * (‖x‖ ^ 2))) := by
    set r : ℝ := ‖x‖ ^ 2
    simpa [r, mul_assoc, mul_left_comm, mul_comm, neg_mul] using
      (show ‖cexp ((Real.pi : ℂ) * I * (r : ℂ) * z₂line t)‖ = rexp (-Real.pi * r) by
        simp [Complex.norm_exp])
  have hnorm (x : ℝ⁸) :
      ‖permI2Kernel w (x, t)‖ =
        ‖φ₀'' (-1 / (z₂line t + 1))‖ * (‖z₂line t + 1‖ ^ 2 * rexp (-(Real.pi * (‖x‖ ^ 2)))) := by
    have hphase' : ‖cexp (-(2 * (↑π * ↑⟪x, w⟫) * I))‖ = (1 : ℝ) := by
      simpa [show (↑(-2 * (π * ⟪x, w⟫)) : ℂ) * I = -(2 * (↑π * ↑⟪x, w⟫) * I) by push_cast; ring]
        using Complex.norm_exp_ofReal_mul_I (-2 * (π * ⟪x, w⟫))
    calc ‖permI2Kernel w (x, t)‖
        = ‖cexp (↑(-2 * (π * ⟪x, w⟫)) * I)‖ *
            ‖MagicFunction.a.ComplexIntegrands.Φ₁' (‖x‖ ^ 2) (z₂line t)‖ := by
          simp [permI2Kernel, mul_assoc]
      _ = ‖MagicFunction.a.ComplexIntegrands.Φ₁' (‖x‖ ^ 2) (z₂line t)‖ := by simp [hphase']
      _ = ‖φ₀'' (-1 / (z₂line t + 1))‖ * ‖z₂line t + 1‖ ^ 2 *
            ‖cexp (Real.pi * I * (‖x‖ ^ 2) * (z₂line t : ℂ))‖ := by
          simp [MagicFunction.a.ComplexIntegrands.Φ₁', norm_pow, mul_assoc]
      _ = ‖φ₀'' (-1 / (z₂line t + 1))‖ *
            (‖z₂line t + 1‖ ^ 2 * rexp (-(Real.pi * (‖x‖ ^ 2)))) := by rw [hexp x, mul_assoc]
  have hgauss_one : (∫ x : ℝ⁸, rexp (-(Real.pi * (‖x‖ ^ 2)))) = (1 : ℝ) := by
    simpa [one_mul] using
      (by simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
          MathlibExt.Gaussian.integral_gaussian_rexp_even (k := 4) (s := 1 / (1 : ℝ))
              (by norm_num) :
        (∫ x : ℝ⁸, rexp (-Real.pi * (1 : ℝ) * (‖x‖ ^ 2))) = (1 / (1 : ℝ)) ^ (4 : ℕ)).trans (by simp)
  have hEq :
      (∫ x : ℝ⁸, ‖permI2Kernel w (x, t)‖) =
        ‖φ₀'' (-1 / (z₂line t + 1))‖ * ‖z₂line t + 1‖ ^ 2 := by
    simp only [funext hnorm, integral_const_mul]; rw [hgauss_one]; ring
  simpa [hEq, mul_comm, ← norm_pow] using
    mul_le_mul_of_nonneg_left hpow (norm_nonneg (φ₀'' (-1 / (z₂line t + 1))))

lemma integrable_integral_norm_permI2Kernel (w : ℝ⁸) :
    Integrable (fun t : ℝ ↦ ∫ x : ℝ⁸, ‖permI2Kernel w (x, t)‖) μIoc01 := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := MagicFunction.PolyFourierCoeffBound.norm_φ₀_le
  refine Integrable.mono' (g := fun _ => (2 : ℝ) * (C₀ : ℝ))
    (by simpa using MeasureTheory.integrable_const (μ := μIoc01) ((2 : ℝ) * (C₀ : ℝ)))
    (by simpa using ((permI2Kernel_measurable (w := w)).norm.prod_swap.integral_prod_right'
      (μ := μIoc01) (ν := (volume : Measure ℝ⁸)))) ?_
  filter_upwards [show ∀ᵐ t : ℝ ∂μIoc01, t ∈ Ioc (0 : ℝ) 1 by
      simpa [μIoc01] using (ae_restrict_mem measurableSet_Ioc : ∀ᵐ t ∂μIoc01, t ∈ Ioc (0 : ℝ) 1),
    show ∀ᵐ t : ℝ ∂μIoc01, t ≠ 1 by
      simpa [Set.mem_singleton_iff] using
        measure_eq_zero_iff_ae_notMem.1 (by simp [μIoc01] : μIoc01 ({(1 : ℝ)} : Set ℝ) = 0)]
    with t ht htne1
  have ht_lt1 : t < 1 := lt_of_le_of_ne ht.2 htne1
  have him_pos : 0 < ((-1 : ℂ) / ((t : ℂ) + I)).im := by
    rw [neg_div, one_div, ← inv_neg]
    exact UpperHalfPlane.im_inv_neg_coe_pos ⟨(t : ℂ) + I, by simp⟩
  let z : UpperHalfPlane := ⟨(-1 : ℂ) / ((t : ℂ) + I), him_pos⟩
  have hz_half : (1 / 2 : ℝ) < z.im := by
    have him : ((-1 : ℂ) / ((t : ℂ) + I)).im = 1 / (t ^ 2 + 1) := by
      simpa using SpherePacking.Integration.im_neg_one_div_ofReal_add_I (t := t)
    simpa [z, UpperHalfPlane.im, him] using
      SpherePacking.Integration.one_half_lt_one_div_sq_add_one_of_mem_Ioo01 ⟨ht.1, ht_lt1⟩
  have hφ₀'' : ‖φ₀'' ((-1 : ℂ) / ((t : ℂ) + I))‖ ≤ (C₀ : ℝ) := calc
    ‖φ₀'' ((-1 : ℂ) / ((t : ℂ) + I))‖
        = ‖φ₀ z‖ := by
          simpa [z] using congrArg norm (φ₀''_def (z := (-1 : ℂ) / ((t : ℂ) + I)) him_pos)
      _ ≤ (C₀ : ℝ) * rexp (-2 * π * z.im) := hC₀ z hz_half
      _ ≤ (C₀ : ℝ) := mul_le_of_le_one_right hC₀_pos.le
          (Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos, z.2.le]))
  have hφ₀''_seg : ‖φ₀'' (-1 / (z₂line t + 1))‖ ≤ (C₀ : ℝ) := by
    rw [z₂line_add_one (t := t)]; simpa using hφ₀''
  rw [Real.norm_of_nonneg (MeasureTheory.integral_nonneg fun _ => norm_nonneg _)]
  linarith [integral_norm_permI2Kernel_bound (w := w) (t := t) ht]

/-- For $w \in \mathbb{R}^8$, `permI2Kernel w` is integrable for the product of Lebesgue measure on
$\mathbb{R}^8$ and `μIoc01`, Lebesgue measure restricted to $(0, 1]$. -/
public lemma integrable_perm_I₂_kernel (w : ℝ⁸) :
    Integrable (permI2Kernel w) ((volume : Measure ℝ⁸).prod μIoc01) :=
  (MeasureTheory.integrable_prod_iff' (μ := (volume : Measure ℝ⁸)) (ν := μIoc01)
    (permI2Kernel_measurable (w := w))).2
    ⟨ae_integrable_permI2Kernel_slice (w := w), integrable_integral_norm_permI2Kernel (w := w)⟩

section PermI12Fourier_Main

/-- Swap order of integration over `volume × μIoc01` and rewrite the inner integral using `g`. -/
private lemma integral_integral_swap_muIoc01
    {V : Type*} [MeasureSpace V] [MeasureTheory.SFinite (volume : Measure V)]
    {f : V → ℝ → ℂ} {g : ℝ → ℂ}
    (hint : Integrable (Function.uncurry f) ((volume : Measure V).prod μIoc01))
    (hfg : ∀ t ∈ Set.Ioc (0 : ℝ) 1, (∫ x : V, f x t) = g t) :
    (∫ x : V, ∫ t : ℝ, f x t ∂μIoc01) = ∫ t : ℝ, g t ∂μIoc01 := by
  rw [show (∫ x : V, ∫ t : ℝ, f x t ∂μIoc01) =
      ∫ t : ℝ, ∫ x : V, f x t ∂(volume : Measure V) ∂μIoc01 from by
    simpa using (MeasureTheory.integral_integral_swap (μ := volume) (ν := μIoc01) hint)]
  refine MeasureTheory.integral_congr_ae <|
    (ae_restrict_iff' (μ := (volume : Measure ℝ)) measurableSet_Ioc).2 <|
      Filter.Eventually.of_forall fun t ht => by simp [hfg t ht]

/-- Convert a curve integral of `scalarOneForm Φ` over `segment a b` into an integral over
`Ioc 0 1` using the line parametrisation `lineMap a b = zline` and direction `b - a`. -/
private lemma curveIntegral_segment_scalarOneForm_eq_intervalIntegral
    (Φ : ℂ → ℂ) (zline : ℝ → ℂ) (a b : ℂ)
    (hzline : ∀ t : ℝ, AffineMap.lineMap a b t = zline t) :
    (∫ᶜ z in Path.segment a b, scalarOneForm Φ z) =
      ∫ t in Ioc (0 : ℝ) 1, Φ (zline t) * (b - a) := by
  rw [MathlibExt.Geometry.SpherePacking.Contour.curveIntegral_segment_eq_intervalIntegral a b Φ
    zline (fun t _ => hzline t), intervalIntegral.integral_of_le zero_le_one]
  exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun _ => mul_comm _ _)

/--
Shared decomposition driving the Fourier-to-curveIntegral rewrites for `I₁` and `I₂`.
Given a radial function `I_fn` with `I_apply : I_fn x = I' (‖x‖²)`, a change-of-variables
formula `hI'` rewriting `I' (‖x‖²)` as an interval integral on `Ioc 0 1`, a product kernel
`permIKernel` with integrability and slice integrals, and a parametrisation `lineMap a b = zline`,
this concludes that `𝓕 I_fn w = ∫ᶜ z in Path.segment a b, scalarOneForm (Φ_fourier (‖w‖²)) z`.
-/
private lemma fourier_eq_curveIntegral_segment_of
    {I_fn : ℝ⁸ → ℂ} {I' : ℝ → ℂ} {Φ_fourier : ℝ → ℂ → ℂ}
    {permIKernel : ℝ⁸ → ℝ⁸ × ℝ → ℂ} {zline : ℝ → ℂ} (a b : ℂ) (w : ℝ⁸)
    (I_apply : ∀ x : ℝ⁸, I_fn x = I' (‖x‖ ^ 2))
    (hI' : ∀ x : ℝ⁸,
      cexp (↑(-2 * (π * ⟪x, w⟫)) * I) * I' (‖x‖ ^ 2) =
        ∫ t in Ioc (0 : ℝ) 1, permIKernel w (x, t))
    (hint : Integrable (Function.uncurry fun x t ↦ permIKernel w (x, t))
      ((volume : Measure ℝ⁸).prod μIoc01))
    (hslice : ∀ t ∈ Ioc (0 : ℝ) 1,
      (∫ x : ℝ⁸, permIKernel w (x, t)) = Φ_fourier (‖w‖ ^ 2) (zline t) * (b - a))
    (hzline : ∀ t : ℝ, AffineMap.lineMap a b t = zline t) :
    𝓕 I_fn w =
      (∫ᶜ z in Path.segment a b, scalarOneForm (Φ_fourier (‖w‖ ^ 2)) z) := by
  rw [fourier_eq' I_fn w]
  simp only [smul_eq_mul, I_apply, mul_assoc]
  calc
    (∫ x : ℝ⁸, cexp (↑(-2 * (π * ⟪x, w⟫)) * I) * I' (‖x‖ ^ 2)) =
        ∫ x : ℝ⁸, ∫ t in Ioc (0 : ℝ) 1, permIKernel w (x, t) :=
      MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hI')
    _ = ∫ t in Ioc (0 : ℝ) 1, Φ_fourier (‖w‖ ^ 2) (zline t) * (b - a) := by
        simpa [μIoc01] using
          integral_integral_swap_muIoc01 (V := ℝ⁸) hint hslice
    _ = (∫ᶜ z in Path.segment a b, scalarOneForm (Φ_fourier (‖w‖ ^ 2)) z) :=
        (curveIntegral_segment_scalarOneForm_eq_intervalIntegral (Φ_fourier (‖w‖ ^ 2))
          zline a b hzline).symm

/-- For $w \in \mathbb{R}^8$, the Fourier transform
$\widehat{I_1}(w) = \int_{\mathbb{R}^8} I_1(x)\, e^{-2\pi i \langle x, w \rangle}\,dx$ of the
Schwartz function `I₁` is the complex line integral
$\int \Phi_1^{\mathcal{F}}(\lVert w \rVert^2, z)\,dz$ along the vertical segment from $-1$ to
$-1 + i$, where $\Phi_1^{\mathcal{F}}$ = `Φ₁_fourier`. -/
public lemma fourier_I₁_eq_curveIntegral (w : ℝ⁸) :
    (𝓕 (I₁ : ℝ⁸ → ℂ)) w =
      (∫ᶜ z in Path.segment (-1 : ℂ) ((-1 : ℂ) + I),
        scalarOneForm (Φ₁_fourier (‖w‖ ^ 2)) z) := by
  refine fourier_eq_curveIntegral_segment_of (a := (-1 : ℂ)) (b := (-1 : ℂ) + I)
    (w := w) (zline := z₁line) (I' := RealIntegrals.I₁') (Φ_fourier := Φ₁_fourier)
    (permIKernel := permI1Kernel) I₁_apply ?_
    (integrable_perm_I₁_kernel (w := w)) ?_ lineMap_z₁line
  · intro x
    have h1 : RealIntegrals.I₁' (‖x‖ ^ 2) =
        ∫ t in Ioc (0 : ℝ) 1, (I : ℂ) * Φ₁' (‖x‖ ^ 2) (z₁line t) := by
      rw [I₁'_eq_curveIntegral_segment, curveIntegral_segment_scalarOneForm_eq_intervalIntegral
        (Φ₁' (‖x‖ ^ 2)) z₁line (-1 : ℂ) ((-1 : ℂ) + I) lineMap_z₁line]
      exact MeasureTheory.integral_congr_ae (.of_forall fun t => by ring)
    rw [h1, ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_congr_ae (.of_forall fun t => ?_)
    simp [permI1Kernel]
  · intro t ht
    rw [show ((-1 : ℂ) + I) - (-1 : ℂ) = I from by ring, mul_comm]
    simpa using integral_permI1Kernel_x (w := w) (t := t) ht

/-- For $w \in \mathbb{R}^8$, the Fourier transform
$\widehat{I_2}(w) = \int_{\mathbb{R}^8} I_2(x)\, e^{-2\pi i \langle x, w \rangle}\,dx$ of the
Schwartz function `I₂` is the complex line integral
$\int \Phi_1^{\mathcal{F}}(\lVert w \rVert^2, z)\,dz$ along the horizontal segment from $-1 + i$ to
$i$, where $\Phi_1^{\mathcal{F}}$ = `Φ₁_fourier`. -/
public lemma fourier_I₂_eq_curveIntegral (w : ℝ⁸) :
    (𝓕 (I₂ : ℝ⁸ → ℂ)) w =
      (∫ᶜ z in Path.segment ((-1 : ℂ) + I) I,
        scalarOneForm (Φ₁_fourier (‖w‖ ^ 2)) z) := by
  refine fourier_eq_curveIntegral_segment_of (a := (-1 : ℂ) + I) (b := (I : ℂ))
    (w := w) (zline := z₂line) (I' := RealIntegrals.I₂') (Φ_fourier := Φ₁_fourier)
    (permIKernel := permI2Kernel) I₂_apply ?_
    (integrable_perm_I₂_kernel (w := w)) ?_ lineMap_z₂line
  · intro x
    have h2 : RealIntegrals.I₂' (‖x‖ ^ 2) =
        ∫ t in Ioc (0 : ℝ) 1, Φ₁' (‖x‖ ^ 2) (z₂line t) := by
      rw [I₂'_eq_curveIntegral_segment, curveIntegral_segment_scalarOneForm_eq_intervalIntegral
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

end PermI12Fourier_Main
end Integral_Permutations
end
end MagicFunction.a.Fourier

namespace MagicFunction.a.Fourier

noncomputable section

open scoped FourierTransform RealInnerProductSpace Topology Interval
open MagicFunction.a.SchwartzIntegrals MagicFunction.FourierEigenfunctions SchwartzMap Filter
open Filter SpherePacking MathlibExt.RadialSchwartz MeasureTheory Set
    Complex Real
open MagicFunction.a.ComplexIntegrands

local notation "ℝ⁸" => EuclideanSpace ℝ (Fin 8)

/-- `φ₀ τ → 0` as `Im τ → ∞`. -/
private lemma tendsto_φ₀_atImInfty : Tendsto φ₀ UpperHalfPlane.atImInfty (𝓝 0) := by
  obtain ⟨C₀, -, hC₀⟩ := MagicFunction.PolyFourierCoeffBound.norm_φ₀_le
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
  exact hC₀ z (lt_of_lt_of_le (by norm_num) hz)

/-- The Möbius map `τ ↦ -1 / (τ - 1)` of the upper half-plane. -/
private def negInvSubOne (τ : UpperHalfPlane) : UpperHalfPlane :=
  ⟨-1 / ((τ : ℂ) - 1), by
    rw [neg_div, one_div, ← inv_neg]
    exact UpperHalfPlane.im_inv_neg_coe_pos ⟨(τ : ℂ) - 1, by simpa using τ.im_pos⟩⟩

/-- For real $r$, $\Phi_3'(r, z) \to 0$ as $z \to 1$ within the closure of the wedge
$W = \{z \in \mathbb{C} : \operatorname{Im} z > \lvert \operatorname{Re} z - 1 \rvert\}$
(`wedgeSet`), the point $1$ included, where
$\Phi_3'(r, z) = \varphi_0''\big(-1/(z - 1)\big)\,(z - 1)^2\, e^{\pi i r z}$ (`Φ₃'`), `φ₀''` is
$\varphi_0$ extended to $\mathbb{C}$ by $0$ outside $\mathbb{H}$, and Lean's $x/0 = 0$ gives
$\Phi_3'(r, 1) = 0$. -/
public lemma tendsto_Φ₃'_one_within_closure_wedgeSet (r : ℝ) :
    Tendsto (Φ₃' r) (𝓝[closure wedgeSet] (1 : ℂ)) (𝓝 0) :=
  MathlibExt.Geometry.SpherePacking.Contour.tendsto_Ψ₁'_one_within_closure_wedgeSet_of
    (ψS := fun τ => -φ₀ τ) (ψT' := fun z => φ₀'' (-1 / (z - 1)) * (z - 1) ^ 2)
    (Ψ₁' := Φ₃') (gAct := negInvSubOne) (k := 2) (by norm_num) (fun _ _ => rfl) (by simp)
    (by simpa using tendsto_φ₀_atImInfty.neg)
    (fun {z} _ => by
      change (-1 / (z - 1)).im = _
      simp [div_eq_mul_inv, Complex.inv_im, sub_eq_add_neg])
    (fun {z} hz => by
      rw [neg_neg, ← φ₀''_coe_upperHalfPlane]
      rfl)
    mem_upperHalfPlane_of_mem_closure_wedgeSet_ne_one
    (fun {z} hz => by simpa using closure_wedgeSet_subset_abs_re_sub_one_le_im (a := z) hz) r

section Integral_Permutations

open MeasureTheory Set Complex Real

/-- The contour permutation identity underlying the Fourier invariance of the `I₁`/`I₂` part. -/
private lemma perm_I12_contour (r : ℝ) :
    (∫ᶜ z in Path.segment (-1 : ℂ) ((-1 : ℂ) + Complex.I),
          scalarOneForm (Φ₁_fourier r) z) +
        ∫ᶜ z in Path.segment ((-1 : ℂ) + Complex.I) Complex.I,
          scalarOneForm (Φ₁_fourier r) z =
      (∫ᶜ z in Path.segment (1 : ℂ) ((1 : ℂ) + Complex.I),
            scalarOneForm (Φ₃' r) z) +
          ∫ᶜ z in Path.segment ((1 : ℂ) + Complex.I) Complex.I,
            scalarOneForm (Φ₃' r) z :=
  perm_I12_contour_mobiusInv_wedgeSet
    (Ψ₁_fourier := Φ₁_fourier)
    (Ψ₁' := Φ₃')
    (Ψ₁_fourier_eq_deriv_mul := Φ₁_fourier_eq_deriv_mobiusInv_mul_Φ₃')
    (closed_ω_wedgeSet := fun r => Contour.closedOneFormOn_scalarOneForm_wedgeSet
      (Φ₃'_holo (r := r)) (by
        simpa [ContinuousWithinAt, (show Φ₃' r (1 : ℂ) = 0 by simp [Φ₃'])] using
          tendsto_Φ₃'_one_within_closure_wedgeSet (r := r)))
    (r := r)

theorem perm_I₁_I₂ :
    FourierTransform.fourierCLE ℂ (SchwartzMap ℝ⁸ ℂ) (I₁ + I₂ : SchwartzMap ℝ⁸ ℂ) =
      (I₃ + I₄ : SchwartzMap ℝ⁸ ℂ) := by
  ext w
  simp only [FourierTransform.fourierCLE_apply, FourierAdd.fourier_add, add_apply, I₃_apply,
    I₄_apply, fourier_coe]
  rw [fourier_I₁_eq_curveIntegral (w := w), fourier_I₂_eq_curveIntegral (w := w),
    I₃'_add_I₄'_eq_curveIntegral_segments (r := ‖w‖ ^ 2)]
  simpa using perm_I12_contour (r := ‖w‖ ^ 2)

theorem perm_I₃_I₄ :
    FourierTransform.fourierCLE ℂ (SchwartzMap ℝ⁸ ℂ) (I₃ + I₄ : SchwartzMap ℝ⁸ ℂ) =
      (I₁ + I₂ : SchwartzMap ℝ⁸ ℂ) := by
  rw [← perm_I₁_I₂]
  simpa using
    SchwartzMap.fourierCLE_fourierCLE_of_even (I₁ + I₂) fun _ => by simp [I₁, I₂]

theorem perm_I₆ : FourierTransform.fourierCLE ℂ (SchwartzMap ℝ⁸ ℂ) I₆ = I₅ := by
  simpa [← perm_I₅] using SchwartzMap.fourierCLE_fourierCLE_of_even I₅ fun _ => by
    simp [I₅, RadialSchwartz.schwartzMap_multidimensional_of_schwartzMap_real, compCLM_apply]

end Integral_Permutations

section Eigenfunction

/-- The magic function $a$ (`a`), the radial Schwartz function on $\mathbb{R}^8$ with
$a(x) = I_1'(\lVert x \rVert^2) + \dots + I_6'(\lVert x \rVert^2)$, where $I_1'$, ..., $I_6'$ are
`RealIntegrals.I₁'`, ..., `RealIntegrals.I₆'`, is invariant under the Fourier transform
$\hat f(w) = \int_{\mathbb{R}^8} f(x)\, e^{-2\pi i \langle x, w \rangle}\,dx$: $\hat a = a$
[Via, Proposition 1]. -/
public theorem eig_a : FourierTransform.fourierCLE ℂ (SchwartzMap ℝ⁸ ℂ) a = a := by
  rw [show a = I₁ + I₂ + I₃ + I₄ + I₅ + I₆ from rfl,
    show I₁ + I₂ + I₃ + I₄ + I₅ + I₆ = (I₁ + I₂) + (I₃ + I₄) + I₅ + I₆ by ac_rfl,
    map_add, map_add, map_add, perm_I₁_I₂, perm_I₅, perm_I₃_I₄, perm_I₆]
  ac_rfl

end Eigenfunction
end
end MagicFunction.a.Fourier

end MathlibExt.Geometry.SpherePacking
