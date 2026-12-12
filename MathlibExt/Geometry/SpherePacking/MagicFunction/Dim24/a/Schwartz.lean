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
`MathlibExt`; adapted to dimension 24 and weight -8 (the kernel `φ` of Cohn,
Kumar, Miller, Radchenko and Viazovska in place of Viazovska's `φ₀`); split the source file into
several files; adapted the proofs to the current Mathlib API and replaced helpers by Mathlib or
ATLAS declarations.
-/

module

public import MathlibExt.Geometry.SpherePacking.MagicFunction.Dim24.a.IntegralEstimates
public import MathlibExt.Geometry.SpherePacking.MagicFunction.Dim8.a.Schwartz

/-! # The Schwartz property of the 24-dimensional eigenfunction `a`

Smoothness and decay of the radial profiles `I₂₄₁'`, ..., `I₂₄₆'`, the Schwartz functions they
define on `ℝ` (after a smooth cutoff on `(-∞, 0)`) and on `ℝ²⁴`, and the Schwartz function
`a₂₄ = I₁ + ⋯ + I₆` on `ℝ²⁴` with `a₂₄ x = a₂₄' (‖x‖²)` [CKMRV, Lemma 2.1].

## Main definitions

* `a₂₄Profile`: a Schwartz function on `ℝ` agreeing with `a₂₄'` on `[0, ∞)`.
* `a₂₄`: the `+1` Fourier eigenfunction of [CKMRV, (2.6)] as a Schwartz function on `ℝ²⁴`.

## Main statements

* `a₂₄_apply`: `a₂₄ x = a₂₄' (‖x‖ ^ 2)`.

## References

* [CKMRV] H. Cohn, A. Kumar, S. D. Miller, D. Radchenko, M. Viazovska, *The sphere packing
  problem in dimension 24*, Ann. of Math. 185 (2017), arXiv:1603.06518, Section 2.
-/

namespace MathlibExt.Geometry.SpherePacking.Dim24

open scoped Topology ContDiff SchwartzMap
open Complex Real Set MeasureTheory Filter intervalIntegral SchwartzMap
open MathlibExt.Geometry.SpherePacking.MagicFunction.Parametrisations

noncomputable section

namespace a.Schwartz.SmoothI24Common

open SpherePacking.Integration MathlibExt.RadialSchwartz

/-! The coefficient `coeff`, the Möbius argument `arg` and their basic bounds are the
dimension-free declarations of the 8-dimensional port. -/
open MathlibExt.Geometry.SpherePacking.MagicFunction.a.Schwartz.SmoothI24Common
  (coeff arg coeff_norm_le continuous_coeff)

/-- For $z : \mathbb{R} \to \mathbb{C}$ and $s, c \in \mathbb{C}$ (`shift` and `prefactor`), the
function $t \mapsto c\,\varphi(-1/(z(t) + s))\,(z(t) + s)^{10}$, where $\varphi$ is `φ₂₄''`, the
kernel of [CKMRV, (2.1)] extended by $0$ outside $\mathbb{H}$. -/
@[expose] public def hf (z : ℝ → ℂ) (shift prefactor : ℂ) : ℝ → ℂ :=
    fun t : ℝ => prefactor * (φ₂₄'' (arg z shift t) * (z t + shift) ^ (10 : ℕ))

/-- Let $z : \mathbb{R} \to \mathbb{C}$ be continuous and $s, c \in \mathbb{C}$. If, for every
$t \in (0, 1)$, $z(t) + s \ne 0$ and $\operatorname{Im}(-1/(z(t) + s)) > 0$, then `hf z s c`,
$t \mapsto c\,\varphi(-1/(z(t) + s))\,(z(t) + s)^{10}$ with $\varphi$ = `φ₂₄''`, is continuous on
$(0, 1)$. -/
public lemma continuousOn_hf {z : ℝ → ℂ} (shift prefactor : ℂ)
    (hz : Continuous z)
    (hden : ∀ t, t ∈ Ioo (0 : ℝ) 1 → z t + shift ≠ 0)
    (harg_im_pos : ∀ t, t ∈ Ioo (0 : ℝ) 1 → 0 < (arg z shift t).im) :
    ContinuousOn (hf z shift prefactor) (Ioo (0 : ℝ) 1) := by
  have harg : ContinuousOn (arg z shift) (Ioo (0 : ℝ) 1) :=
    continuousOn_const.div (hz.continuousOn.add continuousOn_const) hden
  exact continuousOn_const.fun_mul
    ((φ₂₄''_holo.continuousOn.comp harg harg_im_pos).fun_mul
      ((hz.fun_add continuous_const).fun_pow 10).continuousOn)

/-- Let $z : \mathbb{R} \to \mathbb{C}$ and $s, c \in \mathbb{C}$ with $\lvert z(t)\rvert \le 2$ for
every real $t$ and $\lvert s\rvert \le 1$. If $\operatorname{Im}(-1/(z(t) + s)) > 1/2$ for every
$t \in (0, 1)$, then there is $M$ with $\lvert h(t)\rvert \le M$ for every $t \in (0, 1)$, where
$h$ is `hf z s c`, $t \mapsto c\,\varphi(-1/(z(t) + s))\,(z(t) + s)^{10}$ with
$\varphi$ = `φ₂₄''`. -/
public lemma exists_bound_norm_hf {z : ℝ → ℂ} (shift prefactor : ℂ)
    (hnorm : ∀ t : ℝ, ‖z t‖ ≤ 2) (hshift : ‖shift‖ ≤ 1)
    (harg_im_half : ∀ t, t ∈ Ioo (0 : ℝ) 1 → (1 / 2 : ℝ) < (arg z shift t).im) :
    ∃ M, ∀ t ∈ Ioo (0 : ℝ) 1, ‖hf z shift prefactor t‖ ≤ M := by
  rcases exists_pos_norm_φ₂₄''_le with ⟨C₀, hC₀_pos, hC₀⟩
  refine ⟨‖prefactor‖ * (C₀ * rexp (-π) * ((3 : ℝ) ^ (10 : ℕ))), fun t ht => ?_⟩
  have hφle : ‖φ₂₄'' (arg z shift t)‖ ≤ C₀ * rexp (-π) :=
    norm_φ₂₄''_le_mul_exp_neg_pi hC₀_pos.le hC₀ (harg_im_half t ht)
  have hpow : ‖(z t + shift) ^ (10 : ℕ)‖ ≤ (3 : ℝ) ^ (10 : ℕ) := by
    simpa [norm_pow] using pow_le_pow_left₀ (norm_nonneg _)
      ((norm_add_le _ _).trans <| by linarith [hnorm t, hshift]) 10
  calc ‖hf z shift prefactor t‖
      = ‖prefactor‖ * (‖φ₂₄'' (arg z shift t)‖ * ‖(z t + shift) ^ (10 : ℕ)‖) := by simp [hf]
    _ ≤ ‖prefactor‖ * (C₀ * rexp (-π) * ((3 : ℝ) ^ (10 : ℕ))) := by gcongr

/-- Let $z : \mathbb{R} \to \mathbb{C}$ be continuous with $\lvert z(t)\rvert \le 2$ for every real
$t$, and let $s, c \in \mathbb{C}$ with $\lvert s\rvert \le 1$. Suppose that for every
$t \in (0, 1)$, $z(t) + s \ne 0$ and $\operatorname{Im}(-1/(z(t) + s)) > 1/2$. If
$f : \mathbb{R} \to \mathbb{C}$ satisfies $f(x) = \int_{(0, 1)} h(t)\,e^{\pi i x z(t)}\,dt$ for
every real $x$, where $h$ is `hf z s c`, $t \mapsto c\,\varphi(-1/(z(t) + s))\,(z(t) + s)^{10}$
with $\varphi$ = `φ₂₄''`, then $f$ is infinitely differentiable on $\mathbb{R}$. -/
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

end a.Schwartz.SmoothI24Common

namespace a.Schwartz.I1Smooth

open a.RealIntegrands a.ComplexIntegrands a.Schwartz.SmoothI24Common
open MathlibExt.Geometry.SpherePacking.MagicFunction.a.Schwartz.SmoothI24Common (coeff arg)
open SpherePacking.Integration MathlibExt.RadialSchwartz

private lemma arg_z₁'_eq_I_div (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
    arg z₁' (1 : ℂ) t = I / t := by
  change (-1 : ℂ) / (z₁' t + 1) = I / t
  rw [z₁'_eq_of_mem (mem_Icc_of_Ioo ht)]
  field_simp [show (t : ℂ) ≠ 0 from mod_cast ht.1.ne']; ring_nf; simp [Complex.I_sq]

/-- Smoothness of `I₂₄₁'` as a function `ℝ → ℂ`. -/
private theorem I₂₄₁'_contDiff : ContDiff ℝ (⊤ : ℕ∞) I₂₄₁' :=
  contDiff_of_eq_integral_g_Ioo (z := z₁') (shift := (1 : ℂ)) (prefactor := I)
    (f := I₂₄₁') (fun x => by
      simp [I₂₄₁', Φ₁_def, DifferentiationUnderIntegral.g, Φ₁', coeff, hf,
        MagicFunction.a.Schwartz.SmoothI24Common.arg,
        intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
        mul_assoc, mul_left_comm, mul_comm])
    continuous_z₁' norm_z₁'_le_two (by norm_num)
    (fun t ht h0 => by
      have h1 := congrArg Complex.im h0
      exact ht.1.ne' (by simpa [z₁'_eq_of_mem (mem_Icc_of_Ioo ht)] using h1))
    (fun t ht => by simpa [arg_z₁'_eq_I_div (t := t) ht] using one_div_pos.2 ht.1)
    (fun t ht => by linarith [(one_lt_one_div ht.1) ht.2,
      show (arg z₁' (1 : ℂ) t).im = 1 / t from by simp [arg_z₁'_eq_I_div (t := t) ht]])

end a.Schwartz.I1Smooth

namespace a.Schwartz.I2Smooth

open a.RealIntegrands a.ComplexIntegrands a.Schwartz.SmoothI24Common
open MathlibExt.Geometry.SpherePacking.MagicFunction.a.Schwartz.SmoothI24Common (coeff arg)
open SpherePacking.Integration MathlibExt.RadialSchwartz

private lemma arg_z₂'_im_eq (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
    (arg z₂' (1 : ℂ) t).im = 1 / (t ^ 2 + 1) := by
  have harg : arg z₂' (1 : ℂ) t = (-1 : ℂ) / ((t : ℂ) + I) := by
    change (-1 : ℂ) / (z₂' t + 1) = (-1 : ℂ) / ((t : ℂ) + I)
    simpa [add_left_comm, add_comm, add_assoc] using
      congrArg (fun z : ℂ => (-1 : ℂ) / (z + 1)) (z₂'_eq_of_mem (t := t) (mem_Icc_of_Ioo ht))
  simpa [harg] using im_neg_one_div_ofReal_add_I (t := t)

/-- Smoothness of `I₂₄₂'` as a function `ℝ → ℂ`. -/
private theorem I₂₄₂'_contDiff : ContDiff ℝ (⊤ : ℕ∞) I₂₄₂' :=
  contDiff_of_eq_integral_g_Ioo (z := z₂') (shift := (1 : ℂ)) (prefactor := (1 : ℂ))
    (f := I₂₄₂') (fun x => by
      simp [I₂₄₂', Φ₂_def, DifferentiationUnderIntegral.g, Φ₂', Φ₁', coeff, hf,
        MagicFunction.a.Schwartz.SmoothI24Common.arg,
        intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
        mul_assoc, mul_left_comm, mul_comm])
    continuous_z₂' norm_z₂'_le_two (by norm_num)
    (fun t ht h0 => by
      simpa [z₂'_eq_of_mem (t := t) (mem_Icc_of_Ioo ht), add_left_comm, add_comm] using
        congrArg Complex.im h0)
    (fun t ht => by rw [arg_z₂'_im_eq t ht]; positivity)
    (fun t ht => by
      simpa [arg_z₂'_im_eq (t := t) ht] using one_half_lt_one_div_sq_add_one_of_mem_Ioo01 ht)

end a.Schwartz.I2Smooth

namespace a.Schwartz.I4Smooth

open a.RealIntegrands a.ComplexIntegrands a.Schwartz.SmoothI24Common
open MathlibExt.Geometry.SpherePacking.MagicFunction.a.Schwartz.SmoothI24Common (coeff arg)
open SpherePacking.Integration MathlibExt.RadialSchwartz

private lemma arg_z₄'_im_eq (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
    (arg z₄' (-1 : ℂ) t).im = 1 / (t ^ 2 + 1) := by
  have harg : arg z₄' (-1 : ℂ) t = (-1 : ℂ) / ((-t : ℂ) + I) := by
    change (-1 : ℂ) / (z₄' t + (-1 : ℂ)) = (-1 : ℂ) / ((-t : ℂ) + I)
    simpa [sub_eq_add_neg, add_left_comm, add_comm, add_assoc] using
      congrArg (fun z : ℂ => (-1 : ℂ) / (z - 1)) (z₄'_eq_of_mem (t := t) (mem_Icc_of_Ioo ht))
  simpa [harg] using im_neg_one_div_neg_ofReal_add_I (t := t)

/-- Smoothness of `I₂₄₄'` as a function `ℝ → ℂ`. -/
private theorem I₂₄₄'_contDiff : ContDiff ℝ (⊤ : ℕ∞) I₂₄₄' :=
  contDiff_of_eq_integral_g_Ioo (z := z₄') (shift := (-1 : ℂ)) (prefactor := (-1 : ℂ))
    (f := I₂₄₄') (fun x => by
      simp [I₂₄₄', Φ₄_def, DifferentiationUnderIntegral.g, Φ₄', Φ₃', coeff, hf,
        MagicFunction.a.Schwartz.SmoothI24Common.arg,
        sub_eq_add_neg, intervalIntegral.integral_of_le zero_le_one,
        integral_Ioc_eq_integral_Ioo, mul_assoc, mul_left_comm, mul_comm])
    continuous_z₄' norm_z₄'_le_two (by norm_num)
    (fun t ht h0 => by
      simpa [z₄'_eq_of_mem (t := t) (mem_Icc_of_Ioo ht), sub_eq_add_neg,
        add_left_comm, add_comm, add_assoc] using congrArg Complex.im h0)
    (fun t ht => by rw [arg_z₄'_im_eq t ht]; positivity)
    (fun t ht => by
      simpa [arg_z₄'_im_eq (t := t) ht] using one_half_lt_one_div_sq_add_one_of_mem_Ioo01 ht)

end a.Schwartz.I4Smooth

namespace a.SchwartzProperties

open a.ComplexIntegrands a.RealIntegrands

/-- The contour piece `I₂₄₁'` of [CKMRV, (2.6)] is an infinitely differentiable function
$\mathbb{R} \to \mathbb{C}$. -/
public theorem I₂₄₁'_smooth' : ContDiff ℝ ∞ I₂₄₁' := a.Schwartz.I1Smooth.I₂₄₁'_contDiff

/-- The contour piece `I₂₄₂'` of [CKMRV, (2.6)] is an infinitely differentiable function
$\mathbb{R} \to \mathbb{C}$. -/
public theorem I₂₄₂'_smooth' : ContDiff ℝ ∞ I₂₄₂' := a.Schwartz.I2Smooth.I₂₄₂'_contDiff

/-- `I₂₄₃' x = e^{2πix} I₂₄₁' x`. -/
private lemma I₂₄₃'_eq_exp_mul_I₂₄₁' :
    I₂₄₃' = fun x : ℝ => cexp (2 * π * I * x) * I₂₄₁' x := by
  ext x
  rw [I₂₄₃'_eq, I₂₄₁'_eq, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun t _ => by
    rw [show cexp (↑π * I * ↑x) = cexp (2 * ↑π * I * ↑x) * cexp (-↑π * I * ↑x) by
      rw [← Complex.exp_add]; ring_nf]; ring

/-- The contour piece `I₂₄₃'` of [CKMRV, (2.6)] is an infinitely differentiable function
$\mathbb{R} \to \mathbb{C}$. -/
public theorem I₂₄₃'_smooth' : ContDiff ℝ ∞ I₂₄₃' :=
  I₂₄₃'_eq_exp_mul_I₂₄₁' ▸ (contDiff_const.mul ofRealCLM.contDiff).cexp.mul I₂₄₁'_smooth'

/-- The contour piece `I₂₄₄'` of [CKMRV, (2.6)] is an infinitely differentiable function
$\mathbb{R} \to \mathbb{C}$. -/
public theorem I₂₄₄'_smooth' : ContDiff ℝ ∞ I₂₄₄' := a.Schwartz.I4Smooth.I₂₄₄'_contDiff

/-- `I₂₄₅' x = -2 e^{πix} I₂₄₁' x`. -/
private lemma I₂₄₅'_eq_mul_exp_mul_I₂₄₁' :
    I₂₄₅' = fun x : ℝ ↦ (-2 : ℂ) * cexp (π * I * x) * I₂₄₁' x := by
  ext x; let f : ℝ → ℂ := fun t => (-I) * φ₂₄'' (-1 / (I * t)) * t ^ 10 * cexp (-π * x * t)
  rw [show I₂₄₁' x = (∫ t in (0 : ℝ)..1, f t) * cexp (-π * I * x) by
    rw [show I₂₄₁' x = ∫ t in (0 : ℝ)..1, f t * cexp (-π * I * x) by
      simpa [f, mul_assoc, mul_left_comm, mul_comm] using (I₂₄₁'_eq (r := x))]
    exact intervalIntegral.integral_mul_const _ _,
    show I₂₄₅' x = (-2 : ℂ) * ∫ t in (0 : ℝ)..1, f t by
      simpa [f, mul_assoc, mul_left_comm, mul_comm] using (I₂₄₅'_eq (r := x))]
  linear_combination (2 * ∫ t in (0 : ℝ)..1, f t) *
    (by simp [← Complex.exp_add] : cexp (π * I * x) * cexp (-π * I * x) = 1)

/-- The contour piece `I₂₄₅'` of [CKMRV, (2.6)] is an infinitely differentiable function
$\mathbb{R} \to \mathbb{C}$. -/
public theorem I₂₄₅'_smooth' : ContDiff ℝ ∞ I₂₄₅' := I₂₄₅'_eq_mul_exp_mul_I₂₄₁' ▸
  (contDiff_const.mul (contDiff_const.mul ofRealCLM.contDiff).cexp).mul I₂₄₁'_smooth'

end a.SchwartzProperties

namespace a.Schwartz.I6Smooth

open a.IntegralEstimates.I₆ RadialSchwartz

private theorem I₂₄₆'_contDiffOn_Ioi_neg2 : ContDiffOn ℝ ∞ I₂₄₆' (Ioi (-2 : ℝ)) := by
  obtain ⟨C₀, _, hC₀⟩ := a.IntegralEstimates.I₆.g_norm_bound_uniform
  have hF0 : ContDiffOn ℝ ∞ (fun r => ∫ t in Ici (1 : ℝ), gN 0 r t) (Ioi (-2 : ℝ)) :=
    MathlibExt.contDiffOn_infty_of_hasDerivAt_succ
      (F := fun n r => ∫ t in Ici (1 : ℝ), gN n r t) (s := Ioi (-2 : ℝ))
      isOpen_Ioi (fun n r₀ hr₀ => by
        convert SpherePacking.Integration.SmoothIntegralIciOne.hasDerivAt_integral_gN
          (hf := hφ) (shift := (2 : ℝ))
          (exists_bound_norm_hf := ⟨C₀, fun t ht ↦ by
            simpa [a.IntegralEstimates.I₆.g, hφ, mul_assoc, mul_comm,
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
  simpa [gN, MathlibExt.Geometry.SpherePacking.MagicFunction.a.IntegralEstimates.I₆.coeff] using
    a.IntegralEstimates.I₆.I₂₄₆'_eq_integral_g (r := r)

/-- Smoothness of the cutoff radial profile `r ↦ cutoffC r * I₂₄₆' r`. -/
private theorem cutoffC_mul_I₂₄₆'_contDiff :
    ContDiff ℝ ∞ (fun r : ℝ ↦ cutoffC r * I₂₄₆' r) :=
  contDiff_cutoffC_mul_of_contDiffOn_Ioi_neg1 <| I₂₄₆'_contDiffOn_Ioi_neg2.mono fun x hx => by
    simpa [Set.mem_Ioi] using lt_trans (by norm_num : (-2 : ℝ) < -1) hx

end a.Schwartz.I6Smooth

namespace a.SchwartzProperties

/-- The function $r \mapsto \chi(r)\,I(r)$ is infinitely differentiable on $\mathbb{R}$, where
$I$ is the contour piece `I₂₄₆'` of [CKMRV, (2.6)] and $\chi$ is the smooth cutoff
`RadialSchwartz.cutoffC`, with $\chi(r) = 0$ for $r \le -1/2$ and $\chi(r) = 1$ for $r \ge 0$. -/
public theorem I₂₄₆'_smooth' : ContDiff ℝ ∞ (fun r : ℝ ↦ RadialSchwartz.cutoffC r * I₂₄₆' r) :=
  a.Schwartz.I6Smooth.cutoffC_mul_I₂₄₆'_contDiff

/-- Decay of the contour piece $I$ = `I₂₄₁'` on $[0, \infty)$: for all $k, n \in \mathbb{N}$
there is $C$ such that $\lvert x\rvert^k\,\lVert D^n I(x)\rVert \le C$ for every real $x \ge 0$,
where $D^n I$ is the $n$-th iterated Fréchet derivative of $I$. -/
public theorem I₂₄₁'_decay' : ∀ (k n : ℕ), ∃ C, ∀ (x : ℝ), 0 ≤ x →
    ‖x‖ ^ k * ‖iteratedFDeriv ℝ n I₂₄₁' x‖ ≤ C :=
  a.Schwartz.I1Decay.decay'

/-- Decay of the contour piece $I$ = `I₂₄₂'` on $[0, \infty)$: for all $k, n \in \mathbb{N}$
there is $C$ such that $\lvert x\rvert^k\,\lVert D^n I(x)\rVert \le C$ for every real $x \ge 0$,
where $D^n I$ is the $n$-th iterated Fréchet derivative of $I$. -/
public theorem I₂₄₂'_decay' : ∀ (k n : ℕ), ∃ C, ∀ (x : ℝ), 0 ≤ x →
    ‖x‖ ^ k * ‖iteratedFDeriv ℝ n I₂₄₂' x‖ ≤ C :=
  a.IntegralEstimates.I₂.decay'

/-- Decay of the contour piece $I$ = `I₂₄₃'` on $[0, \infty)$: for all $k, n \in \mathbb{N}$
there is $C$ such that $\lvert x\rvert^k\,\lVert D^n I(x)\rVert \le C$ for every real $x \ge 0$,
where $D^n I$ is the $n$-th iterated Fréchet derivative of $I$. -/
public theorem I₂₄₃'_decay' : ∀ (k n : ℕ), ∃ C, ∀ (x : ℝ), 0 ≤ x →
    ‖x‖ ^ k * ‖iteratedFDeriv ℝ n I₂₄₃' x‖ ≤ C := fun k n ↦ by
  let g3 : ℝ → ℂ := fun x ↦ cexp ((x : ℂ) * ((2 * π : ℂ) * I))
  obtain ⟨C, hC⟩ := MathlibExt.RadialSchwartz.decay_iteratedFDeriv_mul_of_bound_left (f := g3)
    (g := I₂₄₁') (k := k) (n := n) (B := fun m ↦ (2 * π) ^ m)
    (ofRealCLM.contDiff.mul contDiff_const).cexp I₂₄₁'_smooth' (fun m x => by
      simpa [g3, mul_assoc, mul_left_comm, mul_comm, abs_of_nonneg Real.pi_pos.le] using
        MathlibExt.RadialSchwartz.norm_iteratedFDeriv_cexp_mul_ofReal_mul_I_le (a := 2 * π) m x)
    (I₂₄₁'_decay' (k := k))
  exact ⟨C, fun x hx => by
    simpa [I₂₄₃'_eq_exp_mul_I₂₄₁', g3, mul_comm, mul_left_comm] using hC x hx⟩

/-- Decay of the contour piece $I$ = `I₂₄₄'` on $[0, \infty)$: for all $k, n \in \mathbb{N}$
there is $C$ such that $\lvert x\rvert^k\,\lVert D^n I(x)\rVert \le C$ for every real $x \ge 0$,
where $D^n I$ is the $n$-th iterated Fréchet derivative of $I$. -/
public theorem I₂₄₄'_decay' : ∀ (k n : ℕ), ∃ C, ∀ (x : ℝ), 0 ≤ x →
    ‖x‖ ^ k * ‖iteratedFDeriv ℝ n I₂₄₄' x‖ ≤ C :=
  a.IntegralEstimates.I₄.decay'

/-- Decay of the contour piece $I$ = `I₂₄₅'` on $[0, \infty)$: for all $k, n \in \mathbb{N}$
there is $C$ such that $\lvert x\rvert^k\,\lVert D^n I(x)\rVert \le C$ for every real $x \ge 0$,
where $D^n I$ is the $n$-th iterated Fréchet derivative of $I$. -/
public theorem I₂₄₅'_decay' : ∀ (k n : ℕ), ∃ C, ∀ (x : ℝ), 0 ≤ x →
    ‖x‖ ^ k * ‖iteratedFDeriv ℝ n I₂₄₅' x‖ ≤ C := fun k n ↦ by
  let g5 : ℝ → ℂ := fun x ↦ cexp ((x : ℂ) * ((π : ℂ) * I))
  let f5 : ℝ → ℂ := fun x ↦ (-2 : ℂ) * g5 x
  have hg5_smooth : ContDiff ℝ ∞ g5 := (ofRealCLM.contDiff.mul contDiff_const).cexp
  obtain ⟨C, hC⟩ := MathlibExt.RadialSchwartz.decay_iteratedFDeriv_mul_of_bound_left (f := f5)
    (g := I₂₄₁') (k := k) (n := n) (B := fun m ↦ 2 * π ^ m)
    (contDiff_const.mul hg5_smooth) I₂₄₁'_smooth' (fun m x => by
      rw [show iteratedFDeriv ℝ m f5 x = (-2 : ℂ) • iteratedFDeriv ℝ m g5 x by
        simpa [f5, smul_eq_mul, Pi.neg_def] using iteratedFDeriv_const_smul_apply (𝕜 := ℝ) (i := m)
          (a := (-2 : ℂ)) (f := g5) (hg5_smooth.contDiffAt.of_le (by exact_mod_cast le_top)),
        norm_smul, show ‖(-2 : ℂ)‖ = (2 : ℝ) from by simp]
      exact mul_le_mul_of_nonneg_left
        (MathlibExt.RadialSchwartz.norm_iteratedFDeriv_cexp_mul_pi_I_le m x) (by norm_num))
    (I₂₄₁'_decay' (k := k))
  exact ⟨C, fun x hx => by
    simpa [I₂₄₅'_eq_mul_exp_mul_I₂₄₁', f5, g5, mul_comm, mul_left_comm] using hC x hx⟩

/-- Decay of the contour piece $I$ = `I₂₄₆'` on $[0, \infty)$: for all $k, n \in \mathbb{N}$
there is $C$ such that $\lvert x\rvert^k\,\lVert D^n I(x)\rVert \le C$ for every real $x \ge 0$,
where $D^n I$ is the $n$-th iterated Fréchet derivative of $I$. -/
public theorem I₂₄₆'_decay' : ∀ (k n : ℕ), ∃ C, ∀ (x : ℝ), 0 ≤ x →
    ‖x‖ ^ k * ‖iteratedFDeriv ℝ n I₂₄₆' x‖ ≤ C :=
  a.IntegralEstimates.I₆.decay'

end a.SchwartzProperties

namespace a.SchwartzIntegrals

open RadialSchwartz (fCut fCutSchwartz fCut_apply_of_nonneg)
open a.SchwartzProperties

/-- The Schwartz function $r \mapsto \chi(r)\,I(r)$ on $\mathbb{R}$, built with `fCutSchwartz`,
where $I$ is the contour piece `I₂₄₁'` and $\chi$ is the smooth cutoff `cutoffC`, with
$\chi(r) = 0$ for $r \le -1/2$ and $\chi(r) = 1$ for $r \ge 0$. -/
@[expose] public def I₁' : 𝓢(ℝ, ℂ) := fCutSchwartz (f := I₂₄₁') I₂₄₁'_smooth' I₂₄₁'_decay'
/-- The Schwartz function $r \mapsto \chi(r)\,I(r)$ on $\mathbb{R}$, built with `fCutSchwartz`,
where $I$ is the contour piece `I₂₄₂'` and $\chi$ is the smooth cutoff `cutoffC`, with
$\chi(r) = 0$ for $r \le -1/2$ and $\chi(r) = 1$ for $r \ge 0$. -/
@[expose] public def I₂' : 𝓢(ℝ, ℂ) := fCutSchwartz (f := I₂₄₂') I₂₄₂'_smooth' I₂₄₂'_decay'
/-- The Schwartz function $r \mapsto \chi(r)\,I(r)$ on $\mathbb{R}$, built with `fCutSchwartz`,
where $I$ is the contour piece `I₂₄₃'` and $\chi$ is the smooth cutoff `cutoffC`, with
$\chi(r) = 0$ for $r \le -1/2$ and $\chi(r) = 1$ for $r \ge 0$. -/
@[expose] public def I₃' : 𝓢(ℝ, ℂ) := fCutSchwartz (f := I₂₄₃') I₂₄₃'_smooth' I₂₄₃'_decay'
/-- The Schwartz function $r \mapsto \chi(r)\,I(r)$ on $\mathbb{R}$, built with `fCutSchwartz`,
where $I$ is the contour piece `I₂₄₄'` and $\chi$ is the smooth cutoff `cutoffC`, with
$\chi(r) = 0$ for $r \le -1/2$ and $\chi(r) = 1$ for $r \ge 0$. -/
@[expose] public def I₄' : 𝓢(ℝ, ℂ) := fCutSchwartz (f := I₂₄₄') I₂₄₄'_smooth' I₂₄₄'_decay'
/-- The Schwartz function $r \mapsto \chi(r)\,I(r)$ on $\mathbb{R}$, built with `fCutSchwartz`,
where $I$ is the contour piece `I₂₄₅'` and $\chi$ is the smooth cutoff `cutoffC`, with
$\chi(r) = 0$ for $r \le -1/2$ and $\chi(r) = 1$ for $r \ge 0$. -/
@[expose] public def I₅' : 𝓢(ℝ, ℂ) := fCutSchwartz (f := I₂₄₅') I₂₄₅'_smooth' I₂₄₅'_decay'

/-- The Schwartz function $r \mapsto \chi(r)\,I(r)$ on $\mathbb{R}$, where $I$ is the contour
piece `I₂₄₆'` and $\chi$ is the smooth cutoff `cutoffC`, with $\chi(r) = 0$ for $r \le -1/2$
and $\chi(r) = 1$ for $r \ge 0$. -/
@[expose] public def I₆' : 𝓢(ℝ, ℂ) where
  toFun := RadialSchwartz.fCut I₂₄₆'
  smooth' := by simpa [RadialSchwartz.fCut.eq_unfold] using I₂₄₆'_smooth'
  decay' := by
    simpa [RadialSchwartz.fCut.eq_unfold] using
      RadialSchwartz.cutoffC_mul_decay_of_nonneg_of_contDiff
      (f := I₂₄₆') (hg_smooth := I₂₄₆'_smooth') I₂₄₆'_decay'

/-- For a Schwartz function $f$ on $\mathbb{R}$, the radial Schwartz function
$x \mapsto f(\lVert x\rVert^2)$ on $\mathbb{R}^{24}$ (`EuclideanSpace ℝ (Fin 24)`). -/
public abbrev liftSchwartz (f : 𝓢(ℝ, ℂ)) : 𝓢(EuclideanSpace ℝ (Fin 24), ℂ) :=
  RadialSchwartz.schwartzMap_multidimensional_of_schwartzMap_real (EuclideanSpace ℝ (Fin 24)) f

/-- The Schwartz function $x \mapsto I(\lVert x\rVert^2)$ on $\mathbb{R}^{24}$, the lift of `I₁'`,
where $I$ is the contour piece `I₂₄₁'` (see `I₁_apply`). -/
@[expose] public def I₁ : 𝓢(EuclideanSpace ℝ (Fin 24), ℂ) := liftSchwartz I₁'
/-- The Schwartz function $x \mapsto I(\lVert x\rVert^2)$ on $\mathbb{R}^{24}$, the lift of `I₂'`,
where $I$ is the contour piece `I₂₄₂'` (see `I₂_apply`). -/
@[expose] public def I₂ : 𝓢(EuclideanSpace ℝ (Fin 24), ℂ) := liftSchwartz I₂'
/-- The Schwartz function $x \mapsto I(\lVert x\rVert^2)$ on $\mathbb{R}^{24}$, the lift of `I₃'`,
where $I$ is the contour piece `I₂₄₃'` (see `I₃_apply`). -/
@[expose] public def I₃ : 𝓢(EuclideanSpace ℝ (Fin 24), ℂ) := liftSchwartz I₃'
/-- The Schwartz function $x \mapsto I(\lVert x\rVert^2)$ on $\mathbb{R}^{24}$, the lift of `I₄'`,
where $I$ is the contour piece `I₂₄₄'` (see `I₄_apply`). -/
@[expose] public def I₄ : 𝓢(EuclideanSpace ℝ (Fin 24), ℂ) := liftSchwartz I₄'
/-- The Schwartz function $x \mapsto I(\lVert x\rVert^2)$ on $\mathbb{R}^{24}$, the lift of `I₅'`,
where $I$ is the contour piece `I₂₄₅'` (see `I₅_apply`). -/
@[expose] public def I₅ : 𝓢(EuclideanSpace ℝ (Fin 24), ℂ) := liftSchwartz I₅'
/-- The Schwartz function $x \mapsto I(\lVert x\rVert^2)$ on $\mathbb{R}^{24}$, the lift of `I₆'`,
where $I$ is the contour piece `I₂₄₆'` (see `I₆_apply`). -/
@[expose] public def I₆ : 𝓢(EuclideanSpace ℝ (Fin 24), ℂ) := liftSchwartz I₆'

/-- For real $r \ge 0$, the Schwartz function `I₁'` takes the value `I₂₄₁' r` at $r$. -/
@[simp] public lemma I₁'_apply_of_nonneg (r : ℝ) (hr : 0 ≤ r) :
    (I₁' : ℝ → ℂ) r = I₂₄₁' r := fCut_apply_of_nonneg _ hr
/-- For real $r \ge 0$, the Schwartz function `I₂'` takes the value `I₂₄₂' r` at $r$. -/
@[simp] public lemma I₂'_apply_of_nonneg (r : ℝ) (hr : 0 ≤ r) :
    (I₂' : ℝ → ℂ) r = I₂₄₂' r := fCut_apply_of_nonneg _ hr
/-- For real $r \ge 0$, the Schwartz function `I₃'` takes the value `I₂₄₃' r` at $r$. -/
@[simp] public lemma I₃'_apply_of_nonneg (r : ℝ) (hr : 0 ≤ r) :
    (I₃' : ℝ → ℂ) r = I₂₄₃' r := fCut_apply_of_nonneg _ hr
/-- For real $r \ge 0$, the Schwartz function `I₄'` takes the value `I₂₄₄' r` at $r$. -/
@[simp] public lemma I₄'_apply_of_nonneg (r : ℝ) (hr : 0 ≤ r) :
    (I₄' : ℝ → ℂ) r = I₂₄₄' r := fCut_apply_of_nonneg _ hr
/-- For real $r \ge 0$, the Schwartz function `I₅'` takes the value `I₂₄₅' r` at $r$. -/
@[simp] public lemma I₅'_apply_of_nonneg (r : ℝ) (hr : 0 ≤ r) :
    (I₅' : ℝ → ℂ) r = I₂₄₅' r := fCut_apply_of_nonneg _ hr
/-- For real $r \ge 0$, the Schwartz function `I₆'` takes the value `I₂₄₆' r` at $r$. -/
@[simp] public lemma I₆'_apply_of_nonneg (r : ℝ) (hr : 0 ≤ r) :
    (I₆' : ℝ → ℂ) r = I₂₄₆' r := fCut_apply_of_nonneg _ hr

/-- For $x \in \mathbb{R}^{24}$, the Schwartz function `I₁` takes at $x$ the value
$I(\lVert x\rVert^2)$, where $I$ is the contour piece `I₂₄₁'`. -/
public lemma I₁_apply (x : EuclideanSpace ℝ (Fin 24)) : I₁ x = I₂₄₁' (‖x‖ ^ 2) := by
  simp [I₁, sq_nonneg ‖x‖]
/-- For $x \in \mathbb{R}^{24}$, the Schwartz function `I₂` takes at $x$ the value
$I(\lVert x\rVert^2)$, where $I$ is the contour piece `I₂₄₂'`. -/
public lemma I₂_apply (x : EuclideanSpace ℝ (Fin 24)) : I₂ x = I₂₄₂' (‖x‖ ^ 2) := by
  simp [I₂, sq_nonneg ‖x‖]
/-- For $x \in \mathbb{R}^{24}$, the Schwartz function `I₃` takes at $x$ the value
$I(\lVert x\rVert^2)$, where $I$ is the contour piece `I₂₄₃'`. -/
public lemma I₃_apply (x : EuclideanSpace ℝ (Fin 24)) : I₃ x = I₂₄₃' (‖x‖ ^ 2) := by
  simp [I₃, sq_nonneg ‖x‖]
/-- For $x \in \mathbb{R}^{24}$, the Schwartz function `I₄` takes at $x$ the value
$I(\lVert x\rVert^2)$, where $I$ is the contour piece `I₂₄₄'`. -/
public lemma I₄_apply (x : EuclideanSpace ℝ (Fin 24)) : I₄ x = I₂₄₄' (‖x‖ ^ 2) := by
  simp [I₄, sq_nonneg ‖x‖]
/-- For $x \in \mathbb{R}^{24}$, the Schwartz function `I₅` takes at $x$ the value
$I(\lVert x\rVert^2)$, where $I$ is the contour piece `I₂₄₅'`. -/
public lemma I₅_apply (x : EuclideanSpace ℝ (Fin 24)) : I₅ x = I₂₄₅' (‖x‖ ^ 2) := by
  simp [I₅, sq_nonneg ‖x‖]
/-- For $x \in \mathbb{R}^{24}$, the Schwartz function `I₆` takes at $x$ the value
$I(\lVert x\rVert^2)$, where $I$ is the contour piece `I₂₄₆'`. -/
public lemma I₆_apply (x : EuclideanSpace ℝ (Fin 24)) : I₆ x = I₂₄₆' (‖x‖ ^ 2) := by
  simp [I₆, sq_nonneg ‖x‖]

end a.SchwartzIntegrals

open a.SchwartzIntegrals

/-- The Schwartz function $r \mapsto \chi(r)\,a(r)$ on $\mathbb{R}$, the sum
`I₁' + I₂' + I₃' + I₄' + I₅' + I₆'`, where $a$ is the radial profile `a₂₄'` and $\chi$ is the
smooth cutoff `cutoffC`, with $\chi(r) = 0$ for $r \le -1/2$ and $\chi(r) = 1$ for $r \ge 0$; it
agrees with `a₂₄'` on $[0, \infty)$. -/
@[expose] public def a₂₄Profile : 𝓢(ℝ, ℂ) := I₁' + I₂' + I₃' + I₄' + I₅' + I₆'

/-- The $+1$ Fourier eigenfunction $a$ of the 24-dimensional magic function [CKMRV, (2.6)] as a
Schwartz function on $\mathbb{R}^{24}$: $x \mapsto P(\lVert x\rVert^2)$ with $P$ = `a₂₄Profile`,
so that its value at $x$ is `a₂₄'` at $\lVert x\rVert^2$ (see `a₂₄_apply`). -/
@[expose] public def a₂₄ : 𝓢(EuclideanSpace ℝ (Fin 24), ℂ) := liftSchwartz a₂₄Profile

/-- For real $r \ge 0$, the Schwartz function `a₂₄Profile` takes the value `a₂₄' r` at $r$. -/
public lemma a₂₄Profile_apply_of_nonneg (r : ℝ) (hr : 0 ≤ r) : a₂₄Profile r = a₂₄' r := by
  simp [a₂₄Profile, a₂₄', hr]

/-- For $x \in \mathbb{R}^{24}$, the eigenfunction `a₂₄` takes at $x$ the value
$a(\lVert x\rVert^2)$, where $a$ is the radial profile `a₂₄'`. -/
public theorem a₂₄_apply (x : EuclideanSpace ℝ (Fin 24)) : a₂₄ x = a₂₄' (‖x‖ ^ 2) := by
  simp [a₂₄, a₂₄Profile_apply_of_nonneg _ (sq_nonneg ‖x‖)]

/-- The Schwartz function `a₂₄` on $\mathbb{R}^{24}$ is the sum of the six Schwartz functions
`I₁`, `I₂`, `I₃`, `I₄`, `I₅` and `I₆`. -/
public theorem a₂₄_eq_sum : a₂₄ = I₁ + I₂ + I₃ + I₄ + I₅ + I₆ := rfl

end

end MathlibExt.Geometry.SpherePacking.Dim24
