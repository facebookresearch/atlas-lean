/-
Copyright (c) 2025 Sidharth Hariharan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sidharth Hariharan
-/
/-
Attribution and modification notice (Apache License 2.0, Section 4): this file is adapted
from
`SpherePacking/MagicFunction/a/Schwartz/Basic.lean`
in thefundamentaltheor3m/Sphere-Packing-Lean
(https://github.com/thefundamentaltheor3m/Sphere-Packing-Lean) at commit
5df95c5124ba691f0d377dbe8a54d6972276b0ef.
Changes made: ported to Lean 4.36 and Mathlib fc4f59e5; moved the namespaces `MagicFunction` and
`SpherePacking` into `MathlibExt.Geometry.SpherePacking` and `SpherePacking.ForMathlib` into
`MathlibExt`; split the source file into several files; adapted the proofs
to the current Mathlib API and replaced helpers by Mathlib or ATLAS declarations;
then renamed, privatized and deduplicated declarations and cited the published sources by
statement number.
-/

module

public import MathlibExt.Geometry.SpherePacking.MagicFunction.Dim8.a.IntegralEstimates
public import MathlibExt.Analysis.Distribution.RadialSchwartzCutoff
public import MathlibExt.NumberTheory.ModularForms.Quasimodular.Eisenstein
public import MathlibExt.Geometry.SpherePacking.MagicFunction.IntegralParametrisations
public import MathlibExt.Geometry.SpherePacking.ModularForms.Dim8.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
public import MathlibExt.Geometry.SpherePacking.MagicFunction.Measure
public import MathlibExt.NumberTheory.ModularForms.Quasimodular.E2E4E6
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import MathlibExt.NumberTheory.ModularForms.Discriminant.Basic
public import MathlibExt.NumberTheory.ModularForms.SerreDerivative.Basic
public import Mathlib.NumberTheory.ModularForms.RamanujanFormula
public import MathlibExt.NumberTheory.ModularForms.SerreDerivative.AntiSerreDerPos
public import MathlibExt.NumberTheory.ModularForms.ThetaConstants.LevelOneTwoIdentities
public import MathlibExt.NumberTheory.ModularForms.Quasimodular.PhiTransformLemmas
public import MathlibExt.NumberTheory.ModularForms.ThetaConstants.QExpansion
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.ExpDecay

/-! # The Schwartz property of `a`

Smoothness and decay of the radial profiles `I₁'`, ..., `I₆'`, the Schwartz functions
`I₁`, ..., `I₆` on `ℝ⁸`, and the Schwartz function `a = I₁ + ... + I₆`.

## References

* [Via] M. S. Viazovska, *The sphere packing problem in dimension 8*, Ann. of Math. (2) 185 (2017),
  no. 3, 991–1015, arXiv:1603.04246; equations and propositions are numbered as in the
  Annals version.
-/

namespace MathlibExt.Geometry.SpherePacking

open MathlibExt.ThetaConstants MathlibExt.Discriminant MathlibExt.Quasimodular
  MathlibExt.SerreDerivative MathlibExt.ImaginaryAxis MathlibExt.QSeries MathlibExt.SlashGenerators
  MathlibExt.Geometry.SpherePacking.Dim8

local notation "V" => EuclideanSpace ℝ (Fin 8)

open scoped Topology
open Complex Real Set MeasureTheory Filter intervalIntegral

noncomputable section

open scoped ContDiff SchwartzMap
open SchwartzMap

namespace MagicFunction.a.Schwartz.SmoothI24Common

open scoped Topology UpperHalfPlane
open Complex Real Set MeasureTheory Filter intervalIntegral
open MagicFunction.PolyFourierCoeffBound
open MagicFunction.a.ComplexIntegrands
open SpherePacking.Integration
open MathlibExt.RadialSchwartz

/-- For $z : \mathbb{R} \to \mathbb{C}$, the function $t \mapsto \pi i\,z(t)$. For a contour piece
$z$, it is the coefficient of $x$ in the exponent $e^{\pi i x z(t)}$ of the integrands of `I₁'`,
`I₂'` and `I₄'`. -/
@[expose] public def coeff (z : ℝ → ℂ) : ℝ → ℂ := fun t : ℝ => ((π : ℂ) * I) * z t

/-- For $z : \mathbb{R} \to \mathbb{C}$ and $s \in \mathbb{C}$, the function
$t \mapsto -1/(z(t) + s)$, with Lean's convention $-1/0 = 0$; it is the argument fed to `φ₀''`. -/
@[expose] public def arg (z : ℝ → ℂ) (shift : ℂ) : ℝ → ℂ :=
    fun t : ℝ => (-1 : ℂ) / (z t + shift)

/-- For $z : \mathbb{R} \to \mathbb{C}$ and $s, c \in \mathbb{C}$, the function
$t \mapsto c\,\varphi_0''(-1/(z(t) + s))\,(z(t) + s)^2$, where $\varphi_0''$ is $\varphi_0$
extended by $0$ off $\mathbb{H}$ (`φ₀''`) and $-1/0 = 0$. -/
@[expose] public def hf (z : ℝ → ℂ) (shift prefactor : ℂ) : ℝ → ℂ :=
    fun t : ℝ => prefactor * (φ₀'' (arg z shift t) * (z t + shift) ^ (2 : ℕ))

/-- If $z : \mathbb{R} \to \mathbb{C}$ satisfies $\lVert z(t)\rVert \le 2$ for all real $t$, then
$\lVert \pi i\,z(t)\rVert \le 2\pi$ for every real $t$. -/
public lemma coeff_norm_le {z : ℝ → ℂ} (hnorm : ∀ t : ℝ, ‖z t‖ ≤ 2) (t : ℝ) :
    ‖coeff z t‖ ≤ 2 * π := by
  simpa [coeff, mul_assoc, abs_of_nonneg Real.pi_pos.le, mul_comm] using
    mul_le_mul_of_nonneg_left (hnorm t) Real.pi_pos.le

/-- If $z : \mathbb{R} \to \mathbb{C}$ is continuous, then so is $t \mapsto \pi i\,z(t)$
(`coeff z`). -/
public lemma continuous_coeff {z : ℝ → ℂ} (hz : Continuous z) : Continuous (coeff z) := by
  exact continuous_const.fun_mul hz

/-- Let $z : \mathbb{R} \to \mathbb{C}$ be continuous and $s, c \in \mathbb{C}$, and suppose that
$z(t) + s \ne 0$ and $\operatorname{Im}(-1/(z(t) + s)) > 0$ for every $t \in (0, 1)$. Then
$t \mapsto c\,\varphi_0''(-1/(z(t) + s))\,(z(t) + s)^2$ (`hf z s c`) is continuous on $(0, 1)$;
here $\varphi_0''$ is $\varphi_0$ extended by $0$ off $\mathbb{H}$. -/
public lemma continuousOn_hf {z : ℝ → ℂ} (shift prefactor : ℂ)
    (hz : Continuous z)
    (hden : ∀ t, t ∈ Ioo (0 : ℝ) 1 → z t + shift ≠ 0)
    (harg_im_pos : ∀ t, t ∈ Ioo (0 : ℝ) 1 → 0 < (arg z shift t).im) :
    ContinuousOn (hf z shift prefactor) (Ioo (0 : ℝ) 1) := by
  have harg : ContinuousOn (arg z shift) (Ioo (0 : ℝ) 1) :=
    continuousOn_const.div (hz.continuousOn.add continuousOn_const) hden
  exact continuousOn_const.fun_mul
    ((φ₀''_holo.continuousOn.comp harg harg_im_pos).fun_mul
      ((hz.fun_add continuous_const).fun_pow 2).continuousOn)

/-- Let $z : \mathbb{R} \to \mathbb{C}$ and $s, c \in \mathbb{C}$ with $\lVert z(t)\rVert \le 2$ for
all real $t$, $\lVert s\rVert \le 1$, and $\operatorname{Im}(-1/(z(t) + s)) > 1/2$ for every
$t \in (0, 1)$. Then there is $M$ with
$\lVert c\,\varphi_0''(-1/(z(t) + s))\,(z(t) + s)^2\rVert \le M$ (the norm of `hf z s c t`) for
every $t \in (0, 1)$; here $\varphi_0''$ is $\varphi_0$ extended by $0$ off $\mathbb{H}$. -/
public lemma exists_bound_norm_hf {z : ℝ → ℂ} (shift prefactor : ℂ)
    (hnorm : ∀ t : ℝ, ‖z t‖ ≤ 2) (hshift : ‖shift‖ ≤ 1)
    (harg_im_half : ∀ t, t ∈ Ioo (0 : ℝ) 1 → (1 / 2 : ℝ) < (arg z shift t).im) :
    ∃ M, ∀ t ∈ Ioo (0 : ℝ) 1, ‖hf z shift prefactor t‖ ≤ M := by
  rcases norm_φ₀_le with ⟨C₀, hC₀_pos, hC₀⟩
  refine ⟨‖prefactor‖ * (C₀ * rexp (-π) * ((3 : ℝ) ^ (2 : ℕ))), fun t ht => ?_⟩
  have hpos : 0 < (arg z shift t).im :=
    lt_trans (by norm_num : (0 : ℝ) < 1 / 2) (harg_im_half t ht)
  have hφle : ‖φ₀'' (arg z shift t)‖ ≤ C₀ * rexp (-π) :=
    norm_φ₀''_le_mul_exp_neg_pi_of_one_half_lt_im (C₀ := C₀) (hC₀_pos := hC₀_pos)
      (hC₀ := hC₀) (z := ⟨arg z shift t, hpos⟩) (harg_im_half t ht)
  have hpow : ‖(z t + shift) ^ (2 : ℕ)‖ ≤ (3 : ℝ) ^ (2 : ℕ) := by
    simpa [norm_pow] using pow_le_pow_left₀ (norm_nonneg _)
      ((norm_add_le _ _).trans <| by linarith [hnorm t, hshift]) 2
  calc ‖hf z shift prefactor t‖
      = ‖prefactor‖ * (‖φ₀'' (arg z shift t)‖ * ‖(z t + shift) ^ (2 : ℕ)‖) := by simp [hf]
    _ ≤ ‖prefactor‖ * (C₀ * rexp (-π) * ((3 : ℝ) ^ (2 : ℕ))) := by gcongr

/-- Let $z : \mathbb{R} \to \mathbb{C}$ be continuous with $\lVert z(t)\rVert \le 2$ for all real
$t$, and let $s, c \in \mathbb{C}$ with $\lVert s\rVert \le 1$. Suppose that for every
$t \in (0, 1)$, $z(t) + s \ne 0$, $\operatorname{Im}(-1/(z(t) + s)) > 0$ and
$\operatorname{Im}(-1/(z(t) + s)) > 1/2$. If $f : \mathbb{R} \to \mathbb{C}$ satisfies, for
every real $x$,

$$f(x) =
  \int_{(0, 1)} c\,\varphi_0''(-1/(z(t) + s))\,(z(t) + s)^2\,e^{\pi i x z(t)}\,dt$$

(a set integral over the open interval $(0, 1)$, of the integrand
`DifferentiationUnderIntegral.g` built from `coeff z` and `hf z s c`), then $f$ is smooth
($C^\infty$). Here $\varphi_0''$ is $\varphi_0$ extended by $0$ off $\mathbb{H}$ (`φ₀''`). -/
public theorem contDiff_of_eq_integral_g_Ioo {z : ℝ → ℂ} {shift prefactor : ℂ} {f : ℝ → ℂ}
    (hfEq :
      ∀ x : ℝ, f x = ∫ t in Ioo (0 : ℝ) 1,
        DifferentiationUnderIntegral.g (coeff := coeff z) (hf := hf z shift prefactor) x t)
    (hz : Continuous z)
    (hnorm : ∀ t : ℝ, ‖z t‖ ≤ 2) (hshift : ‖shift‖ ≤ 1)
    (hden : ∀ t, t ∈ Ioo (0 : ℝ) 1 → z t + shift ≠ 0)
    (harg_im_pos : ∀ t, t ∈ Ioo (0 : ℝ) 1 → 0 < (arg z shift t).im)
    (harg_im_half : ∀ t, t ∈ Ioo (0 : ℝ) 1 → (1 / 2 : ℝ) < (arg z shift t).im) :
    ContDiff ℝ (⊤ : ℕ∞) f := by
  simpa [funext hfEq] using
    (DifferentiationUnderIntegral.contDiff_integral_g_Ioo
      (coeff := coeff z) (hf := hf z shift prefactor)
      (continuousOn_hf shift prefactor hz hden harg_im_pos)
      (continuous_coeff hz)
      (exists_bound_norm_hf shift prefactor hnorm hshift harg_im_half)
      (coeff_norm_le hnorm))

end MagicFunction.a.Schwartz.SmoothI24Common

namespace MagicFunction.a.Schwartz.I1Smooth

open scoped Topology UpperHalfPlane
open Complex Real Set MeasureTheory Filter intervalIntegral
open MagicFunction.Parametrisations MagicFunction.a.RealIntegrals
open MagicFunction.a.RealIntegrands MagicFunction.a.ComplexIntegrands
open MagicFunction.a.Schwartz.SmoothI24Common
open SpherePacking.Integration MathlibExt.RadialSchwartz

private lemma arg_z₁'_eq_I_div (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
    arg z₁' (1 : ℂ) t = I / t := by
  change (-1 : ℂ) / (z₁' t + 1) = I / t
  rw [z₁'_eq_of_mem (mem_Icc_of_Ioo ht)]
  field_simp [show (t : ℂ) ≠ 0 from mod_cast ht.1.ne']; ring_nf; simp [Complex.I_sq]

/-- The integral $I_1'$ (`RealIntegrals.I₁'`), as a function $\mathbb{R} \to \mathbb{C}$, is smooth
($C^\infty$). -/
@[fun_prop] public theorem I₁'_contDiff : ContDiff ℝ (⊤ : ℕ∞) I₁' :=
  contDiff_of_eq_integral_g_Ioo (z := z₁') (shift := (1 : ℂ)) (prefactor := I)
    (f := I₁') (fun x => by
      simp [RealIntegrals.I₁', MagicFunction.a.RealIntegrands.Φ₁_def,
        DifferentiationUnderIntegral.g, Φ₁', coeff, hf, SmoothI24Common.arg,
        intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
        mul_assoc, mul_left_comm, mul_comm])
    continuous_z₁' norm_z₁'_le_two (by norm_num)
    (fun t ht h0 => by
      have h1 := congrArg Complex.im h0
      exact ht.1.ne' (by simpa [z₁'_eq_of_mem (mem_Icc_of_Ioo ht)] using h1))
    (fun t ht => by simpa [arg_z₁'_eq_I_div (t := t) ht] using one_div_pos.2 ht.1)
    (fun t ht => by linarith [(one_lt_one_div ht.1) ht.2,
      show (arg z₁' (1 : ℂ) t).im = 1 / t from by simp [arg_z₁'_eq_I_div (t := t) ht]])

end MagicFunction.a.Schwartz.I1Smooth

namespace MagicFunction.a.Schwartz.I2Smooth

open scoped Topology UpperHalfPlane
open Complex Real Set MeasureTheory Filter intervalIntegral
open MagicFunction.Parametrisations MagicFunction.a.RealIntegrals
open MagicFunction.a.RealIntegrands MagicFunction.a.ComplexIntegrands
open MagicFunction.a.Schwartz.SmoothI24Common
open SpherePacking.Integration MathlibExt.RadialSchwartz

private lemma arg_z₂'_im_eq (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
    (arg z₂' (1 : ℂ) t).im = 1 / (t ^ 2 + 1) := by
  have harg : arg z₂' (1 : ℂ) t = (-1 : ℂ) / ((t : ℂ) + I) := by
    change (-1 : ℂ) / (z₂' t + 1) = (-1 : ℂ) / ((t : ℂ) + I)
    simpa [add_left_comm, add_comm, add_assoc] using
      congrArg (fun z : ℂ => (-1 : ℂ) / (z + 1)) (z₂'_eq_of_mem (t := t) (mem_Icc_of_Ioo ht))
  simpa [harg] using im_neg_one_div_ofReal_add_I (t := t)

/-- The integral $I_2'$ (`RealIntegrals.I₂'`), as a function $\mathbb{R} \to \mathbb{C}$, is smooth
($C^\infty$). -/
@[fun_prop] public theorem I₂'_contDiff : ContDiff ℝ (⊤ : ℕ∞) I₂' :=
  contDiff_of_eq_integral_g_Ioo (z := z₂') (shift := (1 : ℂ)) (prefactor := (1 : ℂ))
    (f := I₂') (fun x => by
      simp [RealIntegrals.I₂', MagicFunction.a.RealIntegrands.Φ₂_def,
        DifferentiationUnderIntegral.g, Φ₂', Φ₁', coeff, hf, SmoothI24Common.arg,
        intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
        mul_assoc, mul_left_comm, mul_comm])
    continuous_z₂' norm_z₂'_le_two (by norm_num)
    (fun t ht h0 => by
      simpa [z₂'_eq_of_mem (t := t) (mem_Icc_of_Ioo ht), add_left_comm, add_comm] using
        congrArg Complex.im h0)
    (fun t ht => by rw [arg_z₂'_im_eq t ht]; positivity)
    (fun t ht => by
      simpa [arg_z₂'_im_eq (t := t) ht] using one_half_lt_one_div_sq_add_one_of_mem_Ioo01 ht)

end MagicFunction.a.Schwartz.I2Smooth

namespace MagicFunction.a.Schwartz.I4Smooth

open scoped Topology UpperHalfPlane
open Complex Real Set MeasureTheory Filter intervalIntegral
open MagicFunction.Parametrisations
open MagicFunction.a.RealIntegrals
open MagicFunction.a.RealIntegrands
open MagicFunction.a.ComplexIntegrands
open MagicFunction.a.Schwartz.SmoothI24Common
open SpherePacking.Integration MathlibExt.RadialSchwartz

private lemma arg_z₄'_im_eq (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
    (arg z₄' (-1 : ℂ) t).im = 1 / (t ^ 2 + 1) := by
  have harg : arg z₄' (-1 : ℂ) t = (-1 : ℂ) / ((-t : ℂ) + I) := by
    change (-1 : ℂ) / (z₄' t + (-1 : ℂ)) = (-1 : ℂ) / ((-t : ℂ) + I)
    simpa [sub_eq_add_neg, add_left_comm, add_comm, add_assoc] using
      congrArg (fun z : ℂ => (-1 : ℂ) / (z - 1)) (z₄'_eq_of_mem (t := t) (mem_Icc_of_Ioo ht))
  simpa [harg] using im_neg_one_div_neg_ofReal_add_I (t := t)

/-- The integral $I_4'$ (`RealIntegrals.I₄'`), as a function $\mathbb{R} \to \mathbb{C}$, is smooth
($C^\infty$). -/
@[fun_prop] public theorem I₄'_contDiff : ContDiff ℝ (⊤ : ℕ∞) I₄' :=
  contDiff_of_eq_integral_g_Ioo (z := z₄') (shift := (-1 : ℂ)) (prefactor := (-1 : ℂ))
    (f := I₄') (fun x => by
      simp [RealIntegrals.I₄', MagicFunction.a.RealIntegrands.Φ₄_def,
        DifferentiationUnderIntegral.g, Φ₄', Φ₃', coeff, hf, SmoothI24Common.arg, sub_eq_add_neg,
        intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
        mul_assoc, mul_left_comm, mul_comm])
    continuous_z₄' norm_z₄'_le_two (by norm_num)
    (fun t ht h0 => by
      simpa [z₄'_eq_of_mem (t := t) (mem_Icc_of_Ioo ht), sub_eq_add_neg,
        add_left_comm, add_comm, add_assoc] using congrArg Complex.im h0)
    (fun t ht => by rw [arg_z₄'_im_eq t ht]; positivity)
    (fun t ht => by
      simpa [arg_z₄'_im_eq (t := t) ht] using one_half_lt_one_div_sq_add_one_of_mem_Ioo01 ht)

end MagicFunction.a.Schwartz.I4Smooth

namespace MagicFunction.a.SchwartzProperties

open MagicFunction MagicFunction.a MagicFunction.a.RadialFunctions MagicFunction.a.RealIntegrals
  MagicFunction.Parametrisations MagicFunction.a.ComplexIntegrands MagicFunction.a.RealIntegrands
open Set Complex Real MeasureTheory

/-- The integral $I_1'$ (`RealIntegrals.I₁'`), as a function $\mathbb{R} \to \mathbb{C}$, is smooth
($C^\infty$). -/
public theorem I₁'_smooth' : ContDiff ℝ ∞ RealIntegrals.I₁' :=
  MagicFunction.a.Schwartz.I1Smooth.I₁'_contDiff

/-- The integral $I_2'$ (`RealIntegrals.I₂'`), as a function $\mathbb{R} \to \mathbb{C}$, is smooth
($C^\infty$). -/
public theorem I₂'_smooth' : ContDiff ℝ ∞ RealIntegrals.I₂' :=
  MagicFunction.a.Schwartz.I2Smooth.I₂'_contDiff

private lemma I₃'_eq_exp_mul_I₁' :
    RealIntegrals.I₃' = fun x : ℝ => cexp (2 * π * I * x) * RealIntegrals.I₁' x := by
  ext x
  rw [I₃'_eq, I₁'_eq,
    show (cexp (2 * ↑π * I * ↑x) *
        ∫ (t : ℝ) in (0 : ℝ)..1, -I * φ₀'' (-1 / (I * ↑t)) * ↑t ^ 2 *
          cexp (-↑π * I * ↑x) * cexp (-↑π * ↑x * ↑t)) =
      ∫ (t : ℝ) in (0 : ℝ)..1, cexp (2 * ↑π * I * ↑x) *
        (-I * φ₀'' (-1 / (I * ↑t)) * ↑t ^ 2 * cexp (-↑π * I * ↑x) * cexp (-↑π * ↑x * ↑t)) from
      (intervalIntegral.integral_const_mul _ _).symm]
  exact intervalIntegral.integral_congr fun t _ => by
    rw [show cexp (↑π * I * ↑x) = cexp (2 * ↑π * I * ↑x) * cexp (-↑π * I * ↑x) by
      rw [← Complex.exp_add]; ring_nf]; ring

/-- The integral $I_3'$ (`RealIntegrals.I₃'`), as a function $\mathbb{R} \to \mathbb{C}$, is smooth
($C^\infty$). -/
public theorem I₃'_smooth' : ContDiff ℝ ∞ RealIntegrals.I₃' :=
  I₃'_eq_exp_mul_I₁' ▸ (contDiff_const.mul ofRealCLM.contDiff).cexp.mul I₁'_smooth'

/-- The integral $I_4'$ (`RealIntegrals.I₄'`), as a function $\mathbb{R} \to \mathbb{C}$, is smooth
($C^\infty$). -/
public theorem I₄'_smooth' : ContDiff ℝ ∞ RealIntegrals.I₄' :=
  MagicFunction.a.Schwartz.I4Smooth.I₄'_contDiff

private lemma I₅'_eq_mul_exp_mul_I₁' :
    RealIntegrals.I₅' = fun x : ℝ ↦ (-2 : ℂ) * cexp (π * I * x) * RealIntegrals.I₁' x := by
  ext x; let f : ℝ → ℂ := fun t => (-I) * φ₀'' (-1 / (I * t)) * t ^ 2 * cexp (-π * x * t)
  rw [show RealIntegrals.I₁' x = (∫ t in (0 : ℝ)..1, f t) * cexp (-π * I * x) by
    rw [show RealIntegrals.I₁' x = ∫ t in (0 : ℝ)..1, f t * cexp (-π * I * x) by
      simpa [f, mul_assoc, mul_left_comm, mul_comm] using (I₁'_eq (r := x))]
    exact intervalIntegral.integral_mul_const _ _,
    show RealIntegrals.I₅' x = (-2 : ℂ) * ∫ t in (0 : ℝ)..1, f t by
      simpa [f, mul_assoc, mul_left_comm, mul_comm] using (I₅'_eq (r := x))]
  linear_combination (2 * ∫ t in (0 : ℝ)..1, f t) *
    (by simp [← Complex.exp_add] : cexp (π * I * x) * cexp (-π * I * x) = 1)

/-- The integral $I_5'$ (`RealIntegrals.I₅'`), as a function $\mathbb{R} \to \mathbb{C}$, is smooth
($C^\infty$). -/
public theorem I₅'_smooth' : ContDiff ℝ ∞ RealIntegrals.I₅' := I₅'_eq_mul_exp_mul_I₁' ▸
  (contDiff_const.mul (contDiff_const.mul ofRealCLM.contDiff).cexp).mul I₁'_smooth'

end MagicFunction.a.SchwartzProperties

namespace MagicFunction.a.Schwartz.I6Smooth

open scoped Topology
open Complex Real Set MeasureTheory Filter
open MagicFunction.a.RealIntegrals MagicFunction.a.IntegralEstimates.I₆ RadialSchwartz

private theorem I₆'_contDiffOn_Ioi_neg2 :
    ContDiffOn ℝ ∞ MagicFunction.a.RealIntegrals.I₆' (Ioi (-2 : ℝ)) := by
  obtain ⟨C₀, _, hC₀⟩ := MagicFunction.a.IntegralEstimates.I₆.g_norm_bound_uniform
  have hF0 : ContDiffOn ℝ ∞ (fun r => ∫ t in Ici (1 : ℝ), gN 0 r t) (Ioi (-2 : ℝ)) :=
    MathlibExt.contDiffOn_infty_of_hasDerivAt_succ
      (F := fun n r => ∫ t in Ici (1 : ℝ), gN n r t) (s := Ioi (-2 : ℝ))
      isOpen_Ioi (fun n r₀ hr₀ => by
        convert SpherePacking.Integration.SmoothIntegralIciOne.hasDerivAt_integral_gN
          (hf := hφ) (shift := (2 : ℝ))
          (exists_bound_norm_hf := ⟨C₀, fun t ht ↦ by
            simpa [MagicFunction.a.IntegralEstimates.I₆.g, hφ, mul_assoc, mul_comm,
              show rexp (-2 * π * t) * rexp (-π * 0 * t) = rexp (-(π * 2) * t) by
                rw [← Real.exp_add]; ring_nf] using hC₀ 0 t (by simpa using ht)⟩)
          (gN_measurable := fun n x =>
            (aestronglyMeasurable_congr (.of_forall (gN_eq_sharedGN n x))).mp
              (aestronglyMeasurable_gN n x))
          (n := n) (x := r₀) hr₀
          (hF_int :=
            (integrable_congr (.of_forall (gN_eq_sharedGN n r₀))).mp
              (integrable_gN n r₀ hr₀)) using 1
        · exact funext fun r => integral_congr_ae ((ae_restrict_iff' measurableSet_Ici).2 <|
            .of_forall fun t _ ↦ gN_eq_sharedGN n r t)
        · exact integral_congr_ae ((ae_restrict_iff' measurableSet_Ici).2 <|
            .of_forall fun t _ ↦ gN_eq_sharedGN (n + 1) r₀ t)) 0
  refine ((contDiff_const (c := (2 : ℂ))).contDiffOn.mul hF0).congr fun r _ ↦ ?_
  simpa [gN, coeff] using MagicFunction.a.IntegralEstimates.I₆.I₆'_eq_integral_g_Ioo (r := r)

/-- The function $r \mapsto \chi(r)\,I_6'(r)$ on $\mathbb{R}$ is smooth ($C^\infty$), where $I_6'$ =
`RealIntegrals.I₆'` and $\chi$ = `cutoffC` is the smooth cutoff $\chi(r) = \psi(2r + 1)$ with
$\psi$ Mathlib's `Real.smoothTransition`; $\chi$ vanishes for $r \le -1/2$ and equals $1$ for
$r \ge 0$. -/
@[fun_prop] public theorem cutoffC_mul_I₆'_contDiff :
    ContDiff ℝ ∞ (fun r : ℝ ↦ cutoffC r * RealIntegrals.I₆' r) :=
  contDiff_cutoffC_mul_of_contDiffOn_Ioi_neg1 <| I₆'_contDiffOn_Ioi_neg2.mono fun x hx => by
    simpa [Set.mem_Ioi] using lt_trans (by norm_num : (-2 : ℝ) < -1) hx

end MagicFunction.a.Schwartz.I6Smooth

namespace MagicFunction.a.SchwartzProperties

open MagicFunction MagicFunction.a MagicFunction.a.RadialFunctions MagicFunction.a.RealIntegrals
open Set Complex Real MeasureTheory

/-- The function $r \mapsto \chi(r)\,I_6'(r)$ on $\mathbb{R}$ is smooth ($C^\infty$), where $I_6'$ =
`RealIntegrals.I₆'` and $\chi$ = `cutoffC` is the smooth cutoff $\chi(r) = \psi(2r + 1)$ with
$\psi$ Mathlib's `Real.smoothTransition`; $\chi$ vanishes for $r \le -1/2$ and equals $1$ for
$r \ge 0$. -/
public theorem I₆'_smooth' : ContDiff ℝ ∞ (fun r : ℝ ↦
    RadialSchwartz.cutoffC r * RealIntegrals.I₆' r) :=
  MagicFunction.a.Schwartz.I6Smooth.cutoffC_mul_I₆'_contDiff

/-- For all $k, n \in \mathbb{N}$ there is $C$ such that
$\lvert x\rvert^k\,\lVert D^n I_1'(x)\rVert \le C$ for every real $x \ge 0$, where $I_1'$ =
`RealIntegrals.I₁'` and $D^n$ is the $n$-th iterated Fréchet derivative (`iteratedFDeriv`). -/
public theorem I₁'_decay' : ∀ (k n : ℕ), ∃ C, ∀ (x : ℝ), 0 ≤ x →
    ‖x‖ ^ k * ‖iteratedFDeriv ℝ n RealIntegrals.I₁' x‖ ≤ C :=
  MagicFunction.a.Schwartz.I1Decay.decay'

/-- For all $k, n \in \mathbb{N}$ there is $C$ such that
$\lvert x\rvert^k\,\lVert D^n I_2'(x)\rVert \le C$ for every real $x \ge 0$, where $I_2'$ =
`RealIntegrals.I₂'` and $D^n$ is the $n$-th iterated Fréchet derivative (`iteratedFDeriv`). -/
public theorem I₂'_decay' : ∀ (k n : ℕ), ∃ C, ∀ (x : ℝ), 0 ≤ x →
    ‖x‖ ^ k * ‖iteratedFDeriv ℝ n RealIntegrals.I₂' x‖ ≤ C :=
  MagicFunction.a.IntegralEstimates.I₂.decay'

/-- For all $k, n \in \mathbb{N}$ there is $C$ such that
$\lvert x\rvert^k\,\lVert D^n I_3'(x)\rVert \le C$ for every real $x \ge 0$, where $I_3'$ =
`RealIntegrals.I₃'` and $D^n$ is the $n$-th iterated Fréchet derivative (`iteratedFDeriv`). -/
public theorem I₃'_decay' : ∀ (k n : ℕ), ∃ C, ∀ (x : ℝ), 0 ≤ x →
    ‖x‖ ^ k * ‖iteratedFDeriv ℝ n RealIntegrals.I₃' x‖ ≤ C := fun k n ↦ by
  let g3 : ℝ → ℂ := fun x ↦ cexp ((x : ℂ) * ((2 * π : ℂ) * I))
  obtain ⟨C, hC⟩ := MathlibExt.RadialSchwartz.decay_iteratedFDeriv_mul_of_bound_left (f := g3)
    (g := RealIntegrals.I₁') (k := k) (n := n) (B := fun m ↦ (2 * π) ^ m)
    (ofRealCLM.contDiff.mul contDiff_const).cexp I₁'_smooth' (fun m x => by
      simpa [g3, mul_assoc, mul_left_comm, mul_comm, abs_of_nonneg Real.pi_pos.le] using
        MathlibExt.RadialSchwartz.norm_iteratedFDeriv_cexp_mul_ofReal_mul_I_le (a := 2 * π) m x)
    (I₁'_decay' (k := k))
  exact ⟨C, fun x hx => by simpa [I₃'_eq_exp_mul_I₁', g3, mul_comm, mul_left_comm] using hC x hx⟩

/-- For all $k, n \in \mathbb{N}$ there is $C$ such that
$\lvert x\rvert^k\,\lVert D^n I_4'(x)\rVert \le C$ for every real $x \ge 0$, where $I_4'$ =
`RealIntegrals.I₄'` and $D^n$ is the $n$-th iterated Fréchet derivative (`iteratedFDeriv`). -/
public theorem I₄'_decay' : ∀ (k n : ℕ), ∃ C, ∀ (x : ℝ), 0 ≤ x →
    ‖x‖ ^ k * ‖iteratedFDeriv ℝ n I₄' x‖ ≤ C :=
  MagicFunction.a.IntegralEstimates.I₄.decay'

/-- For all $k, n \in \mathbb{N}$ there is $C$ such that
$\lvert x\rvert^k\,\lVert D^n I_5'(x)\rVert \le C$ for every real $x \ge 0$, where $I_5'$ =
`RealIntegrals.I₅'` and $D^n$ is the $n$-th iterated Fréchet derivative (`iteratedFDeriv`). -/
public theorem I₅'_decay' : ∀ (k n : ℕ), ∃ C, ∀ (x : ℝ), 0 ≤ x →
    ‖x‖ ^ k * ‖iteratedFDeriv ℝ n I₅' x‖ ≤ C := fun k n ↦ by
  let g5 : ℝ → ℂ := fun x ↦ cexp ((x : ℂ) * ((π : ℂ) * I))
  let f5 : ℝ → ℂ := fun x ↦ (-2 : ℂ) * g5 x
  have hg5_smooth : ContDiff ℝ ∞ g5 := (ofRealCLM.contDiff.mul contDiff_const).cexp
  obtain ⟨C, hC⟩ := MathlibExt.RadialSchwartz.decay_iteratedFDeriv_mul_of_bound_left (f := f5)
    (g := RealIntegrals.I₁') (k := k) (n := n) (B := fun m ↦ 2 * π ^ m)
    (contDiff_const.mul hg5_smooth) I₁'_smooth' (fun m x => by
      rw [show iteratedFDeriv ℝ m f5 x = (-2 : ℂ) • iteratedFDeriv ℝ m g5 x by
        simpa [f5, smul_eq_mul, Pi.neg_def] using iteratedFDeriv_const_smul_apply (𝕜 := ℝ) (i := m)
          (a := (-2 : ℂ)) (f := g5) (hg5_smooth.contDiffAt.of_le (by exact_mod_cast le_top)),
        norm_smul, show ‖(-2 : ℂ)‖ = (2 : ℝ) from by simp]
      exact mul_le_mul_of_nonneg_left
        (MathlibExt.RadialSchwartz.norm_iteratedFDeriv_cexp_mul_pi_I_le m x) (by norm_num))
    (I₁'_decay' (k := k))
  exact ⟨C, fun x hx => by
    simpa [I₅'_eq_mul_exp_mul_I₁', f5, g5, mul_comm, mul_left_comm] using hC x hx⟩

/-- For all $k, n \in \mathbb{N}$ there is $C$ such that
$\lvert x\rvert^k\,\lVert D^n I_6'(x)\rVert \le C$ for every real $x \ge 0$, where $I_6'$ =
`RealIntegrals.I₆'` and $D^n$ is the $n$-th iterated Fréchet derivative (`iteratedFDeriv`). -/
public theorem I₆'_decay' : ∀ (k n : ℕ), ∃ C, ∀ (x : ℝ), 0 ≤ x →
    ‖x‖ ^ k * ‖iteratedFDeriv ℝ n I₆' x‖ ≤ C :=
  MagicFunction.a.IntegralEstimates.I₆.decay'

end MagicFunction.a.SchwartzProperties

namespace MagicFunction.a.SchwartzIntegrals

open RadialSchwartz (fCut fCutSchwartz fCut_apply_of_nonneg)
open MagicFunction.a.SchwartzProperties

/-- The Schwartz function $r \mapsto \chi(r)\,I_1'(r)$ on $\mathbb{R}$ (`fCutSchwartz` applied to
`RealIntegrals.I₁'`), where $I_1'$ = `RealIntegrals.I₁'` and $\chi$ = `cutoffC` is the smooth
cutoff $\chi(r) = \psi(2r + 1)$ with $\psi$ Mathlib's `Real.smoothTransition`. It agrees with
$I_1'$ for $r \ge 0$. -/
@[expose] public def I₁' : 𝓢(ℝ, ℂ) :=
  fCutSchwartz (f := MagicFunction.a.RealIntegrals.I₁') I₁'_smooth' I₁'_decay'
/-- The Schwartz function $r \mapsto \chi(r)\,I_2'(r)$ on $\mathbb{R}$ (`fCutSchwartz` applied to
`RealIntegrals.I₂'`), where $I_2'$ = `RealIntegrals.I₂'` and $\chi$ = `cutoffC` is the smooth
cutoff $\chi(r) = \psi(2r + 1)$ with $\psi$ Mathlib's `Real.smoothTransition`. It agrees with
$I_2'$ for $r \ge 0$. -/
@[expose] public def I₂' : 𝓢(ℝ, ℂ) :=
  fCutSchwartz (f := MagicFunction.a.RealIntegrals.I₂') I₂'_smooth' I₂'_decay'
/-- The Schwartz function $r \mapsto \chi(r)\,I_3'(r)$ on $\mathbb{R}$ (`fCutSchwartz` applied to
`RealIntegrals.I₃'`), where $I_3'$ = `RealIntegrals.I₃'` and $\chi$ = `cutoffC` is the smooth
cutoff $\chi(r) = \psi(2r + 1)$ with $\psi$ Mathlib's `Real.smoothTransition`. It agrees with
$I_3'$ for $r \ge 0$. -/
@[expose] public def I₃' : 𝓢(ℝ, ℂ) :=
  fCutSchwartz (f := MagicFunction.a.RealIntegrals.I₃') I₃'_smooth' I₃'_decay'
/-- The Schwartz function $r \mapsto \chi(r)\,I_4'(r)$ on $\mathbb{R}$ (`fCutSchwartz` applied to
`RealIntegrals.I₄'`), where $I_4'$ = `RealIntegrals.I₄'` and $\chi$ = `cutoffC` is the smooth
cutoff $\chi(r) = \psi(2r + 1)$ with $\psi$ Mathlib's `Real.smoothTransition`. It agrees with
$I_4'$ for $r \ge 0$. -/
@[expose] public def I₄' : 𝓢(ℝ, ℂ) :=
  fCutSchwartz (f := MagicFunction.a.RealIntegrals.I₄') I₄'_smooth' I₄'_decay'
/-- The Schwartz function $r \mapsto \chi(r)\,I_5'(r)$ on $\mathbb{R}$ (`fCutSchwartz` applied to
`RealIntegrals.I₅'`), where $I_5'$ = `RealIntegrals.I₅'` and $\chi$ = `cutoffC` is the smooth
cutoff $\chi(r) = \psi(2r + 1)$ with $\psi$ Mathlib's `Real.smoothTransition`. It agrees with
$I_5'$ for $r \ge 0$. -/
@[expose] public def I₅' : 𝓢(ℝ, ℂ) :=
  fCutSchwartz (f := MagicFunction.a.RealIntegrals.I₅') I₅'_smooth' I₅'_decay'

/-- The Schwartz function $r \mapsto \chi(r)\,I_6'(r)$ on $\mathbb{R}$ (built from `fCut` and
`RealIntegrals.I₆'`), where $I_6'$ = `RealIntegrals.I₆'` and $\chi$ = `cutoffC` is the smooth
cutoff $\chi(r) = \psi(2r + 1)$ with $\psi$ Mathlib's `Real.smoothTransition`. It agrees with
$I_6'$ for $r \ge 0$. -/
@[expose] public def I₆' : 𝓢(ℝ, ℂ) where
  toFun := RadialSchwartz.fCut MagicFunction.a.RealIntegrals.I₆'
  smooth' := by simpa [RadialSchwartz.fCut.eq_unfold] using I₆'_smooth'
  decay' := by
    simpa [RadialSchwartz.fCut.eq_unfold] using
      RadialSchwartz.cutoffC_mul_decay_of_nonneg_of_contDiff
      (f := MagicFunction.a.RealIntegrals.I₆') (hg_smooth := I₆'_smooth') I₆'_decay'

/-- For a Schwartz function $f$ on $\mathbb{R}$, the Schwartz function
$x \mapsto f(\lVert x\rVert^2)$ on the Euclidean space $\mathbb{R}^8$. -/
public abbrev liftSchwartz (f : 𝓢(ℝ, ℂ)) : 𝓢(EuclideanSpace ℝ (Fin 8), ℂ) :=
  RadialSchwartz.schwartzMap_multidimensional_of_schwartzMap_real (EuclideanSpace ℝ (Fin 8)) f

/-- The Schwartz function $x \mapsto f(\lVert x\rVert^2)$ on the Euclidean space $\mathbb{R}^8$,
where $f$ is the Schwartz function `SchwartzIntegrals.I₁'` on $\mathbb{R}$; its value at $x$ is
$I_1'(\lVert x\rVert^2)$, with $I_1'$ = `RealIntegrals.I₁'`. -/
@[expose] public def I₁ : 𝓢(EuclideanSpace ℝ (Fin 8), ℂ) := liftSchwartz I₁'
/-- The Schwartz function $x \mapsto f(\lVert x\rVert^2)$ on the Euclidean space $\mathbb{R}^8$,
where $f$ is the Schwartz function `SchwartzIntegrals.I₂'` on $\mathbb{R}$; its value at $x$ is
$I_2'(\lVert x\rVert^2)$, with $I_2'$ = `RealIntegrals.I₂'`. -/
@[expose] public def I₂ : 𝓢(EuclideanSpace ℝ (Fin 8), ℂ) := liftSchwartz I₂'
/-- The Schwartz function $x \mapsto f(\lVert x\rVert^2)$ on the Euclidean space $\mathbb{R}^8$,
where $f$ is the Schwartz function `SchwartzIntegrals.I₃'` on $\mathbb{R}$; its value at $x$ is
$I_3'(\lVert x\rVert^2)$, with $I_3'$ = `RealIntegrals.I₃'`. -/
@[expose] public def I₃ : 𝓢(EuclideanSpace ℝ (Fin 8), ℂ) := liftSchwartz I₃'
/-- The Schwartz function $x \mapsto f(\lVert x\rVert^2)$ on the Euclidean space $\mathbb{R}^8$,
where $f$ is the Schwartz function `SchwartzIntegrals.I₄'` on $\mathbb{R}$; its value at $x$ is
$I_4'(\lVert x\rVert^2)$, with $I_4'$ = `RealIntegrals.I₄'`. -/
@[expose] public def I₄ : 𝓢(EuclideanSpace ℝ (Fin 8), ℂ) := liftSchwartz I₄'
/-- The Schwartz function $x \mapsto f(\lVert x\rVert^2)$ on the Euclidean space $\mathbb{R}^8$,
where $f$ is the Schwartz function `SchwartzIntegrals.I₅'` on $\mathbb{R}$; its value at $x$ is
$I_5'(\lVert x\rVert^2)$, with $I_5'$ = `RealIntegrals.I₅'`. -/
@[expose] public def I₅ : 𝓢(EuclideanSpace ℝ (Fin 8), ℂ) := liftSchwartz I₅'
/-- The Schwartz function $x \mapsto f(\lVert x\rVert^2)$ on the Euclidean space $\mathbb{R}^8$,
where $f$ is the Schwartz function `SchwartzIntegrals.I₆'` on $\mathbb{R}$; its value at $x$ is
$I_6'(\lVert x\rVert^2)$, with $I_6'$ = `RealIntegrals.I₆'`. -/
@[expose] public def I₆ : 𝓢(EuclideanSpace ℝ (Fin 8), ℂ) := liftSchwartz I₆'

/-- For real $r \ge 0$, the Schwartz function `SchwartzIntegrals.I₁'` takes the value $I_1'(r)$ at
$r$, where $I_1'$ = `RealIntegrals.I₁'`. -/
@[simp] public lemma I₁'_apply_of_nonneg (r : ℝ) (hr : 0 ≤ r) :
    (I₁' : ℝ → ℂ) r = MagicFunction.a.RealIntegrals.I₁' r := fCut_apply_of_nonneg _ hr
/-- For real $r \ge 0$, the Schwartz function `SchwartzIntegrals.I₂'` takes the value $I_2'(r)$ at
$r$, where $I_2'$ = `RealIntegrals.I₂'`. -/
@[simp] public lemma I₂'_apply_of_nonneg (r : ℝ) (hr : 0 ≤ r) :
    (I₂' : ℝ → ℂ) r = MagicFunction.a.RealIntegrals.I₂' r := fCut_apply_of_nonneg _ hr
/-- For real $r \ge 0$, the Schwartz function `SchwartzIntegrals.I₃'` takes the value $I_3'(r)$ at
$r$, where $I_3'$ = `RealIntegrals.I₃'`. -/
@[simp] public lemma I₃'_apply_of_nonneg (r : ℝ) (hr : 0 ≤ r) :
    (I₃' : ℝ → ℂ) r = MagicFunction.a.RealIntegrals.I₃' r := fCut_apply_of_nonneg _ hr
/-- For real $r \ge 0$, the Schwartz function `SchwartzIntegrals.I₄'` takes the value $I_4'(r)$ at
$r$, where $I_4'$ = `RealIntegrals.I₄'`. -/
@[simp] public lemma I₄'_apply_of_nonneg (r : ℝ) (hr : 0 ≤ r) :
    (I₄' : ℝ → ℂ) r = MagicFunction.a.RealIntegrals.I₄' r := fCut_apply_of_nonneg _ hr
/-- For real $r \ge 0$, the Schwartz function `SchwartzIntegrals.I₅'` takes the value $I_5'(r)$ at
$r$, where $I_5'$ = `RealIntegrals.I₅'`. -/
@[simp] public lemma I₅'_apply_of_nonneg (r : ℝ) (hr : 0 ≤ r) :
    (I₅' : ℝ → ℂ) r = MagicFunction.a.RealIntegrals.I₅' r := fCut_apply_of_nonneg _ hr
/-- For real $r \ge 0$, the Schwartz function `SchwartzIntegrals.I₆'` takes the value $I_6'(r)$ at
$r$, where $I_6'$ = `RealIntegrals.I₆'`. -/
@[simp] public lemma I₆'_apply_of_nonneg (r : ℝ) (hr : 0 ≤ r) :
    (I₆' : ℝ → ℂ) r = MagicFunction.a.RealIntegrals.I₆' r := fCut_apply_of_nonneg _ hr

end MagicFunction.a.SchwartzIntegrals

namespace MagicFunction.FourierEigenfunctions

open SchwartzMap

/-- The radial profile of the $+1$ Fourier eigenfunction $a$ [Via, (35)]: the Schwartz function on
$\mathbb{R}$ that is the sum of `SchwartzIntegrals.I₁'`, ..., `SchwartzIntegrals.I₆'`. For
$r \ge 0$ its value is $I_1'(r) + \dots + I_6'(r)$, with $I_1'$, ..., $I_6'$ the integrals
`RealIntegrals.I₁'`, ..., `RealIntegrals.I₆'`. -/
@[expose] public def a' : 𝓢(ℝ, ℂ) :=
    MagicFunction.a.SchwartzIntegrals.I₁'
  + MagicFunction.a.SchwartzIntegrals.I₂'
  + MagicFunction.a.SchwartzIntegrals.I₃'
  + MagicFunction.a.SchwartzIntegrals.I₄'
  + MagicFunction.a.SchwartzIntegrals.I₅'
  + MagicFunction.a.SchwartzIntegrals.I₆'

/-- The $+1$ Fourier eigenfunction $a$ of [Via, (35)], as a radial Schwartz function on the
Euclidean space $\mathbb{R}^8$: $a(x) = a'(\lVert x\rVert^2)$, with $a'$ =
`FourierEigenfunctions.a'`. -/
@[expose] public def a : 𝓢(EuclideanSpace ℝ (Fin 8), ℂ) :=
  RadialSchwartz.schwartzMap_multidimensional_of_schwartzMap_real (EuclideanSpace ℝ (Fin 8)) a'

/-- For every $x \in \mathbb{R}^8$,
$a(x) = I_1'(\lVert x\rVert^2) + \dots + I_6'(\lVert x\rVert^2)$, with $I_1'$, ..., $I_6'$ the
integrals `RealIntegrals.I₁'`, ..., `RealIntegrals.I₆'`: as functions on $\mathbb{R}^8$, $a$ is
the sum of the radial functions `I₁`, ..., `I₆` of `MagicFunction.a.RadialFunctions` (which
carry no cutoff). -/
public theorem a_eq_sum_integrals_RadialFunctions :
    a = MagicFunction.a.RadialFunctions.I₁ + MagicFunction.a.RadialFunctions.I₂
      + MagicFunction.a.RadialFunctions.I₃ + MagicFunction.a.RadialFunctions.I₄
      + MagicFunction.a.RadialFunctions.I₅ + MagicFunction.a.RadialFunctions.I₆ := by
  ext x
  open MagicFunction.a.RadialFunctions in
  simp [a, a', I₁, I₂, I₃, I₄, I₅, I₆, sq_nonneg ‖x‖, add_assoc]

end MagicFunction.FourierEigenfunctions

end

end MathlibExt.Geometry.SpherePacking
