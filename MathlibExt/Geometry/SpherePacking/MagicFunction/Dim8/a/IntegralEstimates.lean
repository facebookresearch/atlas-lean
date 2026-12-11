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

public import MathlibExt.Geometry.SpherePacking.MagicFunction.Dim8.a.PolyFourierCoeffBound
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

/-! # Estimates for the contour integrals of `a`

Bounds and Schwartz-type decay estimates for the scalar integrals `I₁'`, `I₂'`, `I₃'`, `I₄'` and
`I₆'`, including the change of variables for `I₁'` and the common skeleton for `I₂'` and `I₄'`.
-/

namespace MathlibExt.Geometry.SpherePacking

open MathlibExt.ThetaConstants MathlibExt.Discriminant MathlibExt.Quasimodular
  MathlibExt.SerreDerivative MathlibExt.ImaginaryAxis MathlibExt.QSeries MathlibExt.SlashGenerators
  MathlibExt.Geometry.SpherePacking.Dim8

local notation "V" => EuclideanSpace ℝ (Fin 8)

open scoped Topology
open Complex Real Set MeasureTheory Filter intervalIntegral

namespace MagicFunction.a.IntegralEstimates

/-- Bound `‖(coeff t) ^ n * g r t‖` from bounds on `‖coeff t‖` and `‖g r t‖`. -/
private lemma norm_pow_mul_mul_le {coeff : ℝ → ℂ} {g : ℝ → ℝ → ℂ} {C G : ℝ} {n : ℕ} {r t : ℝ}
    (hC : 0 ≤ C) (hcoeff : ‖coeff t‖ ≤ C) (hg : ‖g r t‖ ≤ G) :
    ‖(coeff t) ^ n * g r t‖ ≤ C ^ n * G := by
  simpa [norm_mul, norm_pow] using
    mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hcoeff n) hg (norm_nonneg _) (pow_nonneg hC _)

/-- Bound `iteratedDeriv n I` from a set-integral representation with uniform bounds. -/
private lemma iteratedDeriv_bound_of_iteratedDeriv_eq_integral_pow_mul
    {I : ℝ → ℂ} {coeff : ℝ → ℂ} {g : ℝ → ℝ → ℂ} (n : ℕ)
    (hg_bound : ∃ C₀ > 0, ∀ r : ℝ, ∀ t : ℝ, t ∈ Ioo (0 : ℝ) 1 →
      ‖g r t‖ ≤ C₀ * rexp (-π) * 2 * rexp (-π * r))
    (hcoeff : ∀ t ∈ Ioo (0 : ℝ) 1, ‖coeff t‖ ≤ 2 * π)
    (hrepr : iteratedDeriv n I = fun r : ℝ ↦ ∫ t in Ioo (0 : ℝ) 1, (coeff t) ^ n * g r t) :
    ∃ C₁ > 0, ∀ r : ℝ, ‖iteratedDeriv n I r‖ ≤ C₁ * rexp (-π * r) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := hg_bound
  refine ⟨(2 * π) ^ n * (C₀ * rexp (-π) * 2), by positivity, fun r ↦ ?_⟩
  simpa [congrArg (fun f : ℝ → ℂ ↦ f r) hrepr, volume_real_Ioo_of_le zero_le_one] using
    norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioo (0 : ℝ) 1)
      (f := fun t ↦ (coeff t) ^ n * g r t) measure_Ioo_lt_top fun t ht ↦ by
        simpa [mul_assoc, mul_left_comm, mul_comm] using norm_pow_mul_mul_le (n := n)
          (G := C₀ * rexp (-π) * 2 * rexp (-π * r)) (by positivity) (hcoeff t ht) (hC₀ r t ht)

/-- Integrability of `(coeff t) ^ n * g r t` from uniform bounds, on `volume.restrict
`Ioo (0, 1)`. -/
private lemma integrable_pow_mul_of_volume_restrict_Ioo01 {coeff : ℝ → ℂ} {g : ℝ → ℝ → ℂ}
    {n : ℕ} {r : ℝ}
    (hmeas : AEStronglyMeasurable (fun t : ℝ ↦ (coeff t) ^ n * g r t)
      ((volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1)))
    (hcoeff : ∀ t ∈ Ioo (0 : ℝ) 1, ‖coeff t‖ ≤ 2 * π)
    (hg : ∃ C₀ > 0, ∀ r : ℝ, ∀ t : ℝ, t ∈ Ioo (0 : ℝ) 1 →
      ‖g r t‖ ≤ C₀ * rexp (-π) * 2 * rexp (-π * r)) :
    Integrable (fun t : ℝ ↦ (coeff t) ^ n * g r t)
      ((volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1)) := by
  obtain ⟨C₀, _, hC₀⟩ := hg
  have hbd : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1)),
      ‖(coeff t) ^ n * g r t‖ ≤ (2 * π) ^ n * (C₀ * rexp (-π) * 2) * rexp (-π * r) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    simpa [mul_assoc, mul_left_comm, mul_comm] using norm_pow_mul_mul_le
      (G := C₀ * rexp (-π) * 2 * rexp (-π * r)) (n := n) (by positivity) (hcoeff t ht) (hC₀ r t ht)
  simpa [IntegrableOn] using
    Measure.integrableOn_of_bounded (s := Set.univ) (measure_ne_top _ _) hmeas (by simpa using hbd)

/-- Differentiate `x ↦ ∫ (coeff t) ^ n * g x t` under the integral, given uniform bounds on `g` and
the representation `g x t = A t * cexp ((x : ℂ) * coeff t)`. -/
private lemma hasDerivAt_integral_pow_mul_of_uniform_bound_ball_one
    {μ : Measure ℝ} [IsFiniteMeasure μ]
    {coeff : ℝ → ℂ} {g : ℝ → ℝ → ℂ} {A : ℝ → ℂ} {n : ℕ} {x₀ : ℝ}
    (hμ : μ = (volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1))
    (hg_bound : ∃ C₀ > 0, ∀ r : ℝ, ∀ t : ℝ, t ∈ Ioo (0 : ℝ) 1 →
      ‖g r t‖ ≤ C₀ * rexp (-π) * 2 * rexp (-π * r))
    (hcoeff : ∀ t ∈ Ioo (0 : ℝ) 1, ‖coeff t‖ ≤ 2 * π)
    (hg_repr : ∀ r t, g r t = A t * cexp ((r : ℂ) * coeff t))
    (hmeas : ∀ n : ℕ, ∀ x : ℝ, AEStronglyMeasurable (fun t : ℝ ↦ (coeff t) ^ n * g x t) μ)
    (hint : ∀ n : ℕ, ∀ x : ℝ, Integrable (fun t : ℝ ↦ (coeff t) ^ n * g x t) μ) :
    HasDerivAt (fun x : ℝ ↦ ∫ t, (coeff t) ^ n * g x t ∂μ)
      (∫ t, (coeff t) ^ (n + 1) * g x₀ t ∂μ) x₀ := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := hg_bound
  let K : ℝ := (2 * π) ^ (n + 1) * (C₀ * rexp (-π) * 2) * rexp (π) * rexp (-π * x₀)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (x₀ := x₀)
    (s := Metric.ball x₀ 1) (Metric.ball_mem_nhds x₀ one_pos) (.of_forall (hmeas n))
    (hint n x₀) (hmeas (n + 1) x₀)
    (show ∀ᵐ t ∂μ, ∀ x ∈ Metric.ball x₀ (1 : ℝ), ‖(coeff t) ^ (n + 1) * g x t‖ ≤ K from by
      rw [hμ]
      refine (ae_restrict_iff' measurableSet_Ioo).2 <| .of_forall fun t ht r hr ↦ ?_
      refine (norm_pow_mul_mul_le (G := C₀ * rexp (-π) * 2 * rexp (-π * r)) (n := n + 1)
        (by positivity) (hcoeff t ht) (hC₀ r t ht)).trans ?_
      simpa [K, mul_assoc, mul_left_comm, mul_comm] using mul_le_mul_of_nonneg_left
        (show rexp (-π * r) ≤ rexp π * rexp (-π * x₀) by
          have : |r - x₀| < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hr
          simpa [Real.exp_add] using Real.exp_le_exp.2 (by
            nlinarith [Real.pi_pos, abs_lt.1 this |>.1] : (-π * r : ℝ) ≤ π + (-π * x₀)))
        (by positivity : (0 : ℝ) ≤ (2 * π) ^ (n + 1) * (C₀ * rexp (-π) * 2)))
    (integrable_const K) <| ae_of_all _ fun t x _hx ↦ by
      simpa [hg_repr, mul_assoc, mul_left_comm, mul_comm] using
        MathlibExt.RadialSchwartz.hasDerivAt_pow_mul_mul_cexp_ofReal_mul_const
          (a := A t) (c := coeff t) (n := n) (x := x)).2

/-- Express `iteratedDeriv n I` as a set integral of `(coeff t) ^ n * g r t` under suitable
uniform bounds. -/
public lemma iteratedDeriv_eq_setIntegral_pow_mul_of_uniform_bound_ball_one
    {I : ℝ → ℂ} {coeff : ℝ → ℂ} {g : ℝ → ℝ → ℂ} {A : ℝ → ℂ}
    (hI : ∀ r : ℝ, I r = ∫ t in Ioo (0 : ℝ) 1, g r t)
    (hcoeff_cont : Continuous coeff)
    (hg_cont : ∀ r : ℝ, ContinuousOn (g r) (Ioo (0 : ℝ) 1))
    (hg_bound : ∃ C₀ > 0, ∀ r : ℝ, ∀ t : ℝ, t ∈ Ioo (0 : ℝ) 1 →
      ‖g r t‖ ≤ C₀ * rexp (-π) * 2 * rexp (-π * r))
    (hcoeff : ∀ t ∈ Ioo (0 : ℝ) 1, ‖coeff t‖ ≤ 2 * π)
    (hg_repr : ∀ r t, g r t = A t * cexp ((r : ℂ) * coeff t)) :
    ∀ n : ℕ, iteratedDeriv n I = fun r : ℝ ↦ ∫ t in Ioo (0 : ℝ) 1, (coeff t) ^ n * g r t := by
  let μ : Measure ℝ := (volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict_Ioo 0 1
  have hmeas (n : ℕ) (r : ℝ) : AEStronglyMeasurable (fun t : ℝ ↦ (coeff t) ^ n * g r t) μ := by
    simpa [μ, Pi.mul_def, Pi.pow_def] using
      ContinuousOn.aestronglyMeasurable (μ := (volume : Measure ℝ))
      ((hcoeff_cont.pow n).continuousOn.mul (hg_cont r)) measurableSet_Ioo
  have hint (n : ℕ) (r : ℝ) : Integrable (fun t : ℝ ↦ (coeff t) ^ n * g r t) μ :=
    integrable_pow_mul_of_volume_restrict_Ioo01 (hmeas n r) hcoeff hg_bound
  intro n
  induction n with
  | zero => funext r; simp [hI]
  | succ n hn => funext r; simp [iteratedDeriv_succ, hn,
      (show HasDerivAt (fun x : ℝ ↦ ∫ t in Ioo (0 : ℝ) 1, (coeff t) ^ n * g x t)
            (∫ t in Ioo (0 : ℝ) 1, (coeff t) ^ (n + 1) * g r t) r from by
        simpa [μ] using hasDerivAt_integral_pow_mul_of_uniform_bound_ball_one (μ := μ)
          (n := n) (x₀ := r) rfl hg_bound hcoeff hg_repr hmeas hint).deriv]

/-- Variant for iterated derivatives: a uniform exponential bound on `‖iteratedDeriv n I x‖`
implies Schwartz inverse-power decay. -/
public lemma decay_of_bounding_uniform_norm_iteratedDeriv {I : ℝ → ℂ} (n : ℕ)
    (hI : ∃ C₁ > 0, ∀ x : ℝ, 0 ≤ x → ‖iteratedDeriv n I x‖ ≤ C₁ * rexp (-π * x)) (k : ℕ) :
    ∃ C, ∀ x : ℝ, 0 ≤ x → ‖x‖ ^ k * ‖iteratedFDeriv ℝ n I x‖ ≤ C := by
  obtain ⟨C₁, _, hC₁⟩ := hI
  obtain ⟨Cpow, hCpow⟩ :=
    MathlibExt.RadialSchwartz.exists_bound_pow_mul_exp_neg_mul (k := k) (b := π) Real.pi_pos
  refine ⟨C₁ * Cpow, fun x hx => ?_⟩
  calc
    ‖x‖ ^ k * ‖iteratedFDeriv ℝ n I x‖
        ≤ ‖x‖ ^ k * (C₁ * rexp (-π * x)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          simpa [norm_iteratedFDeriv_eq_norm_iteratedDeriv (𝕜 := ℝ) (n := n) (f := I) (x := x)]
            using hC₁ x hx
    _ = C₁ * (x ^ k * rexp (-π * x)) := by
      simp [Real.norm_of_nonneg hx, mul_left_comm, mul_comm]
    _ ≤ C₁ * Cpow := by gcongr; exact hCpow x hx

/-- Schwartz decay from `iteratedDeriv n I = ∫ t ∈ (0,1), coeff t ^ n * g r t`. -/
public lemma decay_of_iteratedDeriv_eq_integral_pow_mul
    {I : ℝ → ℂ} {coeff : ℝ → ℂ} {g : ℝ → ℝ → ℂ}
    (hg_bound :
      ∃ C₀ > 0, ∀ r : ℝ, ∀ t : ℝ, t ∈ Ioo (0 : ℝ) 1 →
        ‖g r t‖ ≤ C₀ * rexp (-π) * 2 * rexp (-π * r))
    (hcoeff : ∀ t ∈ Ioo (0 : ℝ) 1, ‖coeff t‖ ≤ 2 * π)
    (hrepr :
      ∀ n : ℕ,
        iteratedDeriv n I = fun r : ℝ ↦ ∫ t in Ioo (0 : ℝ) 1, (coeff t) ^ n * g r t) (k n : ℕ) :
    ∃ C, ∀ x : ℝ, 0 ≤ x → ‖x‖ ^ k * ‖iteratedFDeriv ℝ n I x‖ ≤ C :=
  let ⟨C₁, hC₁_pos, hC₁⟩ :=
    iteratedDeriv_bound_of_iteratedDeriv_eq_integral_pow_mul (n := n) hg_bound hcoeff (hrepr n)
  decay_of_bounding_uniform_norm_iteratedDeriv (n := n) ⟨C₁, hC₁_pos, fun x _ => hC₁ x⟩ k

namespace I24Common

noncomputable section

open scoped Function UpperHalfPlane Topology Real Complex
open Complex Real Set MeasureTheory MeasureTheory.Measure Filter intervalIntegral
open MagicFunction.PolyFourierCoeffBound MagicFunction.a.ComplexIntegrands

/-- The common coefficient pattern `coeff t = (-π) + (π * I) * shift t`. -/
@[expose] public def coeff (shift : ℝ → ℂ) : ℝ → ℂ :=
  fun t : ℝ ↦ (-π : ℂ) + (π * I) * shift t

/-- If `shift` is continuous, then so is `coeff shift`. -/
public lemma continuous_coeff {shift : ℝ → ℂ} (hshift : Continuous shift) :
    Continuous (coeff shift) := by unfold coeff; fun_prop

/-- Uniform bound `‖coeff t‖ ≤ 2π` on `Ioo (0, 1)` given `‖shift t‖ ≤ 1` there. -/
public lemma coeff_norm_le {shift : ℝ → ℂ} (hshift : ∀ t ∈ Ioo (0 : ℝ) 1, ‖shift t‖ ≤ 1) (t : ℝ)
    (ht : t ∈ Ioo (0 : ℝ) 1) : ‖coeff shift t‖ ≤ 2 * π := by
  have hnorm : ‖(π * I : ℂ)‖ = π := by simp [abs_of_nonneg Real.pi_pos.le]
  calc
    ‖coeff shift t‖
        ≤ ‖(-π : ℂ)‖ + ‖(π * I : ℂ) * shift t‖ := norm_add_le _ _
    _ = π + π * ‖shift t‖ := by rw [norm_mul, hnorm]; simp [abs_of_nonneg Real.pi_pos.le]
    _ ≤ 2 * π := by nlinarith [hshift t ht, Real.pi_pos]

/-- Uniform `‖g r t‖ ≤ C₀ * exp(-π) * 2 * exp(-π * r)` bound on `Ioo (0, 1)`. -/
public lemma g_norm_bound_uniform_of {g : ℝ → ℝ → ℂ} {mob : ℝ → ℂ}
    (haux : ∀ r : ℝ, ∀ t ∈ Ioo (0 : ℝ) 1, ‖g r t‖ ≤ ‖φ₀'' (mob t)‖ * 2 * rexp (-π * r))
    (hmob_im : ∀ t ∈ Ioo (0 : ℝ) 1, (1 / 2 : ℝ) < (mob t).im) :
    ∃ C₀ > 0, ∀ r : ℝ, ∀ t ∈ Ioo (0 : ℝ) 1,
      ‖g r t‖ ≤ C₀ * rexp (-π) * 2 * rexp (-π * r) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := norm_φ₀_le
  refine ⟨C₀, hC₀_pos, fun r t ht ↦ (haux r t ht).trans ?_⟩
  gcongr
  have hpos : 0 < (mob t).im := one_half_pos.trans (hmob_im t ht)
  simpa [φ₀'', hpos] using
    norm_φ₀''_le_mul_exp_neg_pi_of_one_half_lt_im (C₀ := C₀) (hC₀_pos := hC₀_pos) (hC₀ := hC₀)
      (z := ⟨mob t, hpos⟩) (by simpa using hmob_im t ht)

end

end I24Common

end MagicFunction.a.IntegralEstimates

namespace MagicFunction.a.IntegralEstimates.I₂

open scoped Function UpperHalfPlane Topology Real Complex
open MagicFunction.Parametrisations MagicFunction.a.RealIntegrals MagicFunction.a.RadialFunctions
  MagicFunction.PolyFourierCoeffBound
open Complex Real Set MeasureTheory MeasureTheory.Measure Filter intervalIntegral

variable (r : ℝ)

/-- The integrand on `Ioo (0, 1)` whose set integral is `I₂'`. -/
@[expose] public noncomputable def g (r t : ℝ) : ℂ :=
  φ₀'' (-1 / (t + I)) * (t + I) ^ 2 * cexp (-π * I * r) * cexp (π * I * r * t) * cexp (-π * r)

/-- Rewrite `I₂' r` as a set integral of `g r` over `Ioo (0, 1)`. -/
private lemma I₂'_eq_integral_g_Ioo (r : ℝ) : I₂' r = ∫ t in Ioo (0 : ℝ) 1, g r t := by
  simp [I₂'_eq, intervalIntegral.integral_of_le zero_le_one, g, integral_Ioc_eq_integral_Ioo]

/-- A uniform lower bound on the imaginary part of the parametrisation `t ↦ -1 / (t + I)`. -/
public lemma im_parametrisation_lower : ∀ t ∈ Ioo (0 : ℝ) 1, 1 / 2 < (-1 / (↑t + I)).im :=
  fun t ht => by
    simpa [show (-1 / (↑t + I)).im = 1 / (t ^ 2 + 1) by
        simpa using SpherePacking.Integration.im_neg_one_div_ofReal_add_I (t := t)] using
      SpherePacking.Integration.one_half_lt_one_div_sq_add_one_of_mem_Ioo01 ht

/-- A uniform-in-`r` bound on the integrand `g r t` on `Ioo (0, 1)`. -/
public lemma g_norm_bound_uniform :
    ∃ C₀ > 0, ∀ r : ℝ, ∀ t ∈ Ioo (0 : ℝ) 1, ‖g r t‖ ≤ C₀ * rexp (-π) * 2 * rexp (-π * r) :=
  I24Common.g_norm_bound_uniform_of (fun r t ht => by
    rw [g, norm_mul, norm_mul, norm_mul, mul_assoc, mul_assoc, norm_mul]
    gcongr
    · rw [norm_pow, ← normSq_eq_norm_sq, normSq_apply, add_re, ofReal_re, I_re, add_zero, add_im,
        ofReal_im, I_im, zero_add, mul_one]
      nlinarith [ht.1, ht.2]
    · conv_rhs => rw [← one_mul (rexp _), ← one_mul (rexp _)]
      gcongr <;> apply le_of_eq
      · simpa [mul_assoc, mul_left_comm, mul_comm] using norm_exp_ofReal_mul_I (-π * r)
      · simpa [mul_assoc, mul_left_comm, mul_comm] using norm_exp_ofReal_mul_I (π * r * t)
      · rw [norm_exp]; norm_cast) im_parametrisation_lower

noncomputable section Schwartz_Decay

open SchwartzMap

/-- Specialization of `I24Common.coeff` to `shift = fun t => (t : ℂ) - 1`. -/
@[expose] public def coeff : ℝ → ℂ := I24Common.coeff (fun t => (t : ℂ) - 1)

/-- `coeff` is continuous. -/
public lemma continuous_coeff : Continuous coeff :=
  I24Common.continuous_coeff (Complex.continuous_ofReal.sub continuous_const)

/-- `coeff t = -π i + π i t - π`. -/
private lemma coeff_eq_sum (t : ℝ) :
    coeff t = (-π * I : ℂ) + (π * I * (t : ℂ)) + (-π : ℂ) := by
  simp [coeff, I24Common.coeff, sub_eq_add_neg, mul_add, mul_assoc, add_left_comm, add_comm]

/-- The integrand for the `n`-th derivative, obtained by multiplying `g` by `(coeff t) ^ n`. -/
@[expose] public def gN (n : ℕ) (r t : ℝ) : ℂ := (coeff t) ^ n * g r t

/-- On `Ioo 0 1`, `‖coeff t‖ ≤ 2π`. -/
public lemma coeff_norm_le (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
    ‖coeff t‖ ≤ 2 * π :=
  I24Common.coeff_norm_le (shift := fun t => (t : ℂ) - 1)
    (fun t ht => by
      rw [show ((t : ℂ) - 1) = ((t - 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real]
      exact (by grind only [= mem_Ioo, = abs.eq_1, = max_def] : |t - 1| ≤ 1)) t ht

/-- `exp (r * coeff t) = exp (-π i r) * exp (π i r t) * exp (-π r)`. -/
public lemma exp_r_mul_coeff (r t : ℝ) :
    cexp ((r : ℂ) * coeff t) =
      cexp (-π * I * r) * cexp (π * I * r * t) * cexp (-π * r : ℂ) := by
  simp [coeff_eq_sum, Complex.exp_add, add_assoc, mul_assoc, mul_add, mul_left_comm, mul_comm]

/-- Schwartz-style decay estimate for the auxiliary integral `I₂'`. -/
public theorem decay' : ∀ (k n : ℕ), ∃ C, ∀ (x : ℝ), 0 ≤ x →
    ‖x‖ ^ k * ‖iteratedFDeriv ℝ n I₂' x‖ ≤ C :=
  MagicFunction.a.IntegralEstimates.decay_of_iteratedDeriv_eq_integral_pow_mul
    g_norm_bound_uniform coeff_norm_le
    (fun n => iteratedDeriv_eq_setIntegral_pow_mul_of_uniform_bound_ball_one
      (I := I₂') (coeff := coeff) (g := g) (A := fun t => φ₀'' (-1 / (t + I)) * (t + I) ^ 2)
      (hI := I₂'_eq_integral_g_Ioo) (hcoeff_cont := continuous_coeff)
      (hg_cont := fun r => by
        refine ((MagicFunction.a.RealIntegrands.Φ₂_contDiffOn (r := r)).continuousOn.mono
          fun _ hx => mem_Icc_of_Ioo hx).congr fun t ht => ?_
        have hz : z₂' t = (-1 : ℂ) + t + I := z₂'_eq_of_mem (mem_Icc_of_Ioo ht)
        have hexp' : cexp (π * I * r * (z₂' t : ℂ)) =
            cexp (-π * I * r) * cexp (π * I * r * t) * cexp (-π * r : ℂ) := by
          rw [show π * I * r * (z₂' t : ℂ) =
              (-π * I * r : ℂ) + (π * I * r * t : ℂ) + (-π * r : ℂ) by
            rw [hz]; ring_nf; rw [I_sq]; ring, Complex.exp_add, Complex.exp_add]
        simp [MagicFunction.a.RealIntegrands.Φ₂, MagicFunction.a.ComplexIntegrands.Φ₂',
          MagicFunction.a.ComplexIntegrands.Φ₁', g,
          show z₂' t + 1 = t + I by simp [hz, add_left_comm, add_comm], hexp']
        ac_rfl)
      (hg_bound := g_norm_bound_uniform) (hcoeff := coeff_norm_le)
      (hg_repr := fun r t => by rw [exp_r_mul_coeff]; simp [g]; ring) n)

end Schwartz_Decay
end I₂

end MagicFunction.a.IntegralEstimates

namespace MagicFunction.a.IntegralEstimates.I₄

open scoped Function UpperHalfPlane Topology Real Complex
open MagicFunction.Parametrisations MagicFunction.a.RealIntegrals MagicFunction.a.RadialFunctions
  MagicFunction.PolyFourierCoeffBound
open Complex Real Set MeasureTheory MeasureTheory.Measure Filter intervalIntegral

variable (r : ℝ)

/-- The integrand on `Ioo (0, 1)` whose set integral is `I₄'`. -/
@[expose] public noncomputable def g : ℝ → ℝ → ℂ := fun r t ↦
  -1 * φ₀'' (-1 / (-t + I)) * (-t + I) ^ 2 * cexp (π * I * r) * cexp (-π * I * r * t) *
    cexp (-π * r)

/-- Rewrite `I₄' r` as a set integral of `g r` over `Ioo (0, 1)`. -/
private lemma I₄'_eq_integral_g_Ioo (r : ℝ) : I₄' r = ∫ t in Ioo (0 : ℝ) 1, g r t := by
  simp [I₄'_eq, intervalIntegral.integral_of_le zero_le_one, g, integral_Ioc_eq_integral_Ioo]

/-- A uniform lower bound on the imaginary part of the parametrisation `t ↦ -1 / (-t + I)`. -/
public lemma im_parametrisation_lower : ∀ t ∈ Ioo (0 : ℝ) 1, 1 / 2 < (-1 / (-↑t + I)).im :=
  fun t ht => by
    simpa [show (-1 / (-↑t + I)).im = 1 / (t ^ 2 + 1) from by
      simpa using SpherePacking.Integration.im_neg_one_div_neg_ofReal_add_I (t := t)]
      using SpherePacking.Integration.one_half_lt_one_div_sq_add_one_of_mem_Ioo01 ht

/-- A uniform-in-`r` bound on the integrand `g r t` on `Ioo (0, 1)`. -/
public lemma g_norm_bound_uniform :
    ∃ C₀ > 0, ∀ r : ℝ, ∀ t ∈ Ioo (0 : ℝ) 1, ‖g r t‖ ≤ C₀ * rexp (-π) * 2 * rexp (-π * r) :=
  I24Common.g_norm_bound_uniform_of (fun r t ht => by
    rw [g, norm_mul, norm_mul, norm_mul, mul_assoc, mul_assoc, norm_mul, norm_mul, norm_neg,
      norm_one, one_mul]
    gcongr
    · rw [norm_pow, ← normSq_eq_norm_sq, normSq_apply, add_re, neg_re, ofReal_re, I_re, add_zero,
        mul_neg, neg_mul, neg_neg, add_im, neg_im, ofReal_im, neg_zero, I_im, zero_add, mul_one]
      nlinarith [ht.1, ht.2]
    · conv_rhs => rw [← one_mul (rexp _), ← one_mul (rexp _)]
      gcongr <;> apply le_of_eq
      · simpa [mul_assoc, mul_left_comm, mul_comm] using norm_exp_ofReal_mul_I (π * r)
      · simpa [mul_assoc, mul_left_comm, mul_comm] using norm_exp_ofReal_mul_I (-π * r * t)
      · simp [norm_exp]) im_parametrisation_lower

noncomputable section Schwartz_Decay

open SchwartzMap

/-- Specialization of `I24Common.coeff` to `shift = fun t => (1 : ℂ) - (t : ℂ)`. -/
@[expose] public def coeff : ℝ → ℂ := I24Common.coeff (fun t => (1 : ℂ) - (t : ℂ))

/-- The integrand for the `n`-th derivative, obtained by multiplying `g` by `(coeff t) ^ n`. -/
@[expose] public def gN (n : ℕ) (r t : ℝ) : ℂ := (coeff t) ^ n * g r t

/-- Uniform bound `‖coeff t‖ ≤ 2 * π` for `t ∈ Ioo (0, 1)`. -/
public lemma coeff_norm_le (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : ‖coeff t‖ ≤ 2 * π :=
  I24Common.coeff_norm_le (shift := fun t => (1 : ℂ) - (t : ℂ)) (fun t ht => by
    rw [show ((1 : ℂ) - (t : ℂ)) = ((1 - t : ℝ) : ℂ) by push_cast; ring, Complex.norm_real]
    exact (by grind only [= mem_Ioo, = abs.eq_1, = max_def] : |1 - t| ≤ 1)) t ht

/-- Expand `cexp ((r : ℂ) * coeff t)` into the product of exponentials used in `g`. -/
public lemma exp_r_mul_coeff (r t : ℝ) :
    cexp ((r : ℂ) * coeff t) =
      cexp (π * I * r) * cexp (-π * I * r * t) * cexp (-π * r : ℂ) := by
  simp [show coeff t = (π * I : ℂ) + (-π * I * (t : ℂ)) + (-π : ℂ) by
    simp [coeff, I24Common.coeff, sub_eq_add_neg, mul_add, mul_assoc, add_left_comm, add_comm],
    Complex.exp_add, add_assoc, mul_add, mul_left_comm, mul_comm]

/-- Schwartz-style decay estimate for the auxiliary integral `I₄'`. -/
public theorem decay' : ∀ (k n : ℕ), ∃ C, ∀ (x : ℝ), 0 ≤ x →
    ‖x‖ ^ k * ‖iteratedFDeriv ℝ n I₄' x‖ ≤ C :=
  MagicFunction.a.IntegralEstimates.decay_of_iteratedDeriv_eq_integral_pow_mul
    g_norm_bound_uniform coeff_norm_le
    (fun n => iteratedDeriv_eq_setIntegral_pow_mul_of_uniform_bound_ball_one
      (I := I₄') (coeff := coeff) (g := g)
      (A := fun t : ℝ => (-1 : ℂ) * φ₀'' (-1 / (-t + I)) * (-t + I) ^ 2)
      (hI := I₄'_eq_integral_g_Ioo) (hg_cont := fun r => by
        refine ((MagicFunction.a.RealIntegrands.Φ₄_contDiffOn (r := r)).continuousOn.mono
          fun _ hx => mem_Icc_of_Ioo hx).congr fun t ht => ?_
        have hz : z₄' t = (1 : ℂ) - t + I := z₄'_eq_of_mem (mem_Icc_of_Ioo ht)
        have hz_coeff : (π * I : ℂ) * (z₄' t : ℂ) = coeff t := by
          simp [coeff, I24Common.coeff, hz, sub_eq_add_neg, mul_add, mul_assoc, add_left_comm,
            add_comm]
        simp [MagicFunction.a.RealIntegrands.Φ₄, MagicFunction.a.ComplexIntegrands.Φ₄',
          MagicFunction.a.ComplexIntegrands.Φ₃', g,
          show z₄' t - 1 = (-t : ℂ) + I by simp [hz, sub_eq_add_neg, add_assoc, add_comm],
          show cexp (π * I * r * (z₄' t : ℂ)) =
              cexp (π * I * r) * cexp (-π * I * r * t) * cexp (-π * r : ℂ) by
            simpa [mul_assoc, show (r : ℂ) * coeff t = (π * I * r : ℂ) * (z₄' t : ℂ) by
              rw [← hz_coeff]; ring] using exp_r_mul_coeff (r := r) (t := t)]
        ac_rfl)
      (hcoeff_cont := I24Common.continuous_coeff (continuous_const.sub Complex.continuous_ofReal))
      (hg_bound := g_norm_bound_uniform) (hcoeff := coeff_norm_le)
      (hg_repr := fun r t => by rw [exp_r_mul_coeff]; simp [g]; ring) n)

end Schwartz_Decay
end MagicFunction.a.IntegralEstimates.I₄

namespace MagicFunction.a.IntegralEstimates.I₃

open scoped Function UpperHalfPlane Real Complex
open MagicFunction.Parametrisations MagicFunction.a.RealIntegrals MagicFunction.a.RadialFunctions
  MagicFunction.PolyFourierCoeffBound
open Complex Real Set MeasureTheory MeasureTheory.Measure Filter intervalIntegral

noncomputable section

variable (r : ℝ)

/-- The integrand on `Ici 1` obtained from `I₃'` after an inversion change of variables. -/
@[expose] public def g : ℝ → ℝ → ℂ := fun r s ↦ -I
  * φ₀'' (I * s) * (s ^ (-4 : ℤ)) * cexp (π * I * r) * cexp (-π * r / s)

/-- Algebraic identity relating the `I₃'` integrand under the inversion `t ↦ 1 / t`. -/
public lemma inv_integrand_eq_integrand {t : ℝ} (ht₀ : 0 < t) (r : ℝ) (phase : ℂ) :
    (-I : ℂ) * φ₀'' (-1 / (I * t)) * t ^ 2 * phase * cexp (-π * r * t) =
      |(-1 / t ^ 2)| •
        ((-I : ℂ) * φ₀'' (I * (1 / t)) * (1 / t) ^ (-4 : ℤ) * phase * cexp (-π * r / (1 / t))) := by
  simp only [Int.reduceNeg, zpow_neg, real_smul]
  rw [show |-1 / t ^ 2| = 1 / t ^ 2 by simp [neg_div],
    show -1 / (I * t) = I / t by rw [div_mul_eq_div_div_swap, div_I]; ring]
  simp only [neg_mul, ofReal_div, ofReal_one, ofReal_pow, mul_div_assoc', mul_one, div_zpow,
    one_zpow, inv_div, div_one, div_div_eq_mul_div, mul_neg, div_mul_eq_mul_div, one_mul, neg_div']
  rw [eq_div_iff (pow_ne_zero 2 (mod_cast ht₀.ne')), neg_mul, neg_inj]
  ring_nf; ac_rfl

/-- Pointwise bound on `‖g r s‖` on `Ici 1` in terms of `‖φ₀'' (I * s)‖`. -/
public lemma norm_g_le (r : ℝ) :
    ∀ x ∈ Ici 1, ‖g r x‖ ≤ ‖φ₀'' (I * ↑x)‖ * rexp (-π * r / x) := fun s hs => by
  simp only [g, neg_mul, Int.reduceNeg, zpow_neg, norm_neg, norm_mul, norm_I, one_mul, norm_inv,
    norm_zpow, norm_real, norm_eq_abs, norm_exp, neg_re, mul_re, ofReal_re, I_re, mul_zero,
    ofReal_im, I_im, mul_one, zero_mul, mul_im, add_zero, Real.exp_zero, div_ofReal_re, sub_zero]
  conv_rhs => rw [← mul_one ‖φ₀'' (I * ↑s)‖]
  gcongr
  have hs1 : (1 : ℝ) ≤ s := hs
  simpa [abs_of_nonneg (zero_le_one.trans hs1)] using
    inv_le_one_of_one_le₀ (one_le_zpow₀ hs1 <| Int.zero_le_ofNat 4)

/-- The model bound integrand is integrable on `Ici 1`. -/
public lemma integrableOn_mul_exp_neg_two_pi_mul_exp_neg_pi_div (r C₀ : ℝ) :
    IntegrableOn (fun s ↦ C₀ * rexp (-2 * π * s) * rexp (-π * r / s)) (Ici 1) volume := by
  set μ := volume.restrict (Ici (1 : ℝ))
  have h_g : Integrable (fun s ↦ C₀ * rexp (-2 * π * s)) μ :=
    ((integrableOn_Ici_iff_integrableOn_Ioi).mpr
      (integrableOn_exp_mul_Ioi (by linarith [pi_pos]) 1)).const_mul C₀
  have hφ : AEStronglyMeasurable (fun s ↦ rexp (-π * r / s)) μ := by fun_prop
  have hb : ∀ᵐ s ∂μ, ‖rexp (-π * r / s)‖ ≤ rexp (π * |r|) :=
    (ae_restrict_iff' measurableSet_Ici).2 <| .of_forall fun s (hs : 1 ≤ s) ↦ by
      simp only [Real.norm_eq_abs, abs_of_nonneg (exp_pos _).le]
      refine exp_le_exp.mpr <| (le_abs_self _).trans ?_
      rw [abs_div, abs_mul, abs_neg, abs_of_nonneg pi_pos.le, abs_of_nonneg (zero_le_one.trans hs)]
      exact div_le_self (by positivity) hs
  simpa [IntegrableOn, μ, mul_assoc] using h_g.mul_bdd hφ hb

end

end MagicFunction.a.IntegralEstimates.I₃

namespace MagicFunction.a.IntegralEstimates.I₁

noncomputable section

open scoped Function UpperHalfPlane Real Complex
open MagicFunction.Parametrisations MagicFunction.a.RealIntegrals MagicFunction.a.RadialFunctions
  MagicFunction.PolyFourierCoeffBound
open Complex Real Set MeasureTheory MeasureTheory.Measure Filter intervalIntegral

variable (r : ℝ)

/-- The integrand on `Ici 1` obtained from `I₁'` after an inversion change of variables. -/
@[expose] public def g : ℝ → ℝ → ℂ := fun r s ↦
  -I * φ₀'' (I * s) * (s ^ (-4 : ℤ)) * cexp (-π * I * r) * cexp (-π * r / s)

lemma I₁'_eq_integral_Ioc_inv (r : ℝ) :
    I₁' r = ∫ t in Ioc 0 1, |(-1 / t ^ 2)| • (g r (1 / t)) := by
  simp only [I₁'_eq_Ioc, g]
  refine setIntegral_congr_ae₀ nullMeasurableSet_Ioc (ae_of_all _ fun t ht => ?_)
  simpa [mul_assoc, mul_left_comm, mul_comm] using
    (MagicFunction.a.IntegralEstimates.I₃.inv_integrand_eq_integrand (t := t) ht.1 r
      (cexp (-π * I * r)))

/-- Rewrite `I₁' r` as an integral of `g r` over `Ici 1`. -/
private theorem I₁'_eq_integral_Ici_one (r : ℝ) :
    I₁' r = ∫ s in Ici (1 : ℝ), (g r s) :=
  (I₁'_eq_integral_Ioc_inv (r := r)).trans <| by
    simpa using
      (SpherePacking.Integration.InvChangeOfVariables.integral_Ici_one_eq_integral_abs_deriv_smul
        (g := g r)).symm

end

end MagicFunction.a.IntegralEstimates.I₁

namespace MagicFunction.a.Schwartz.I1Decay

noncomputable section

open scoped Topology UpperHalfPlane
open Complex Real Set MeasureTheory Filter
open SpherePacking.Integration (μIciOne)

open MagicFunction.a.RealIntegrals
open MagicFunction.a.IntegralEstimates.I₁


/-- The factor `-π (I + 1 / s)` produced by differentiating the `I₁'` integrand in `r`. -/
@[expose] public def coeff (s : ℝ) : ℂ := (-π : ℂ) * (I + (1 / (s : ℂ)))

/-- The integrand `coeff s ^ n * g r s` of the `n`-th derivative of `I₁'`. -/
@[expose] public def gN (n : ℕ) (r s : ℝ) : ℂ := (coeff s) ^ n * g r s

/-- Constant bounding `‖φ₀ z‖` for `im z ≥ 1 / 2`, from `PolyFourierCoeffBound.norm_φ₀_le`. -/
public noncomputable def Cφ : ℝ := MagicFunction.PolyFourierCoeffBound.norm_φ₀_le.choose

/-- `Cφ` is positive. -/
public lemma Cφ_pos : 0 < Cφ := MagicFunction.PolyFourierCoeffBound.norm_φ₀_le.choose_spec.1

/-- Bound `‖φ₀'' (I * s)‖` for `s ≥ 1`. -/
public lemma norm_φ₀''_le (s : ℝ) (hs : 1 ≤ s) :
    ‖φ₀'' (I * (s : ℂ))‖ ≤ Cφ * rexp (-2 * π * s) := by
  have hpos : 0 < (I * (s : ℂ)).im := by simpa using lt_of_lt_of_le (by norm_num) hs
  let z : ℍ := ⟨I * (s : ℂ), hpos⟩
  have hz_im : z.im = s := by simp [z, UpperHalfPlane.im]
  simpa [Cφ, hz_im, show φ₀'' (I * (s : ℂ)) = φ₀ z by simpa [z] using φ₀''_def hpos] using
    (MagicFunction.PolyFourierCoeffBound.norm_φ₀_le).choose_spec.2 z
      (hz_im ▸ lt_of_lt_of_le (by norm_num : (1/2 : ℝ) < 1) hs)

lemma g_norm_bound (r s : ℝ) (hs : s ∈ Ici (1 : ℝ)) :
    ‖g r s‖ ≤ Cφ * rexp (-2 * π * s) * rexp (-π * r / s) := by
  have hnorm : ‖MagicFunction.a.IntegralEstimates.I₃.g r s‖ = ‖g r s‖ := by
    let A : ℂ := (-I) * φ₀'' (I * s) * (s ^ (-4 : ℤ)) * cexp (-π * r / s)
    simp [show ‖cexp (π * I * r)‖ = (1 : ℝ) by
        simpa [mul_assoc, mul_left_comm, mul_comm] using norm_exp_ofReal_mul_I (π * r),
      show ‖cexp (-(π * I * r))‖ = (1 : ℝ) by
        simpa [mul_assoc, mul_left_comm, mul_comm] using norm_exp_ofReal_mul_I (-π * r),
      show MagicFunction.a.IntegralEstimates.I₃.g r s = A * cexp (π * I * r) by
        simp [MagicFunction.a.IntegralEstimates.I₃.g, A, mul_left_comm, mul_comm],
      show g r s = A * cexp (-π * I * r) by simp [g, A, mul_left_comm, mul_comm]]
  refine ((by simpa [hnorm] using
    MagicFunction.a.IntegralEstimates.I₃.norm_g_le (r := r) s hs :
    ‖g r s‖ ≤ ‖φ₀'' (I * (s : ℂ))‖ * rexp (-π * r / s))).trans ?_
  gcongr; exact norm_φ₀''_le (s := s) hs

/-- On `Ici 1`, `‖coeff s‖ ≤ 2π`. -/
public lemma coeff_norm_le (s : ℝ) (hs : s ∈ Ici (1 : ℝ)) : ‖coeff s‖ ≤ 2 * π := by
  have hs1 : (1 : ℝ) ≤ s := hs
  calc ‖coeff s‖ ≤ (π : ℝ) * (‖I‖ + ‖(1 / (s : ℂ))‖) := by
        rw [coeff, norm_mul, show ‖(-π : ℂ)‖ = (π : ℝ) by
          simp [Complex.norm_real, abs_of_nonneg Real.pi_pos.le]]
        gcongr; exact norm_add_le _ _
    _ ≤ (π : ℝ) * (1 + 1) := by
        gcongr <;> [simp; simpa [one_div, Complex.norm_real] using inv_le_one_of_one_le₀
          (by simpa [abs_of_nonneg (zero_le_one.trans hs1)] using hs1)]
    _ = 2 * π := by ring

lemma gN_norm_bound (n : ℕ) (r s : ℝ) (hs : s ∈ Ici (1 : ℝ)) :
    ‖gN n r s‖ ≤ (2 * π) ^ n * (Cφ * rexp (-2 * π * s) * rexp (-π * r / s)) := by
  simpa [gN, norm_pow, mul_assoc, mul_left_comm, mul_comm] using
    mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (coeff_norm_le (s := s) hs) n)
      (g_norm_bound (r := r) (s := s) hs) (norm_nonneg _) (by positivity)

/-- Continuity of `s ↦ φ₀'' (I * s)` on `Ici 1`. -/
public lemma φ₀''_I_mul_continuousOn :
    ContinuousOn (fun s : ℝ ↦ φ₀'' (I * (s : ℂ))) (Ici (1 : ℝ)) :=
  (continuousOn_const.mul
    (MagicFunction.a.RealIntegrands.Φ₆_contDiffOn (r := (0 : ℝ))).continuousOn :
    ContinuousOn (fun s : ℝ ↦ (-I) * MagicFunction.a.RealIntegrands.Φ₆ (r := (0 : ℝ)) s)
      (Ici (1 : ℝ))).congr fun s hs => by
    simp [MagicFunction.a.ComplexIntegrands.Φ₆',
      MagicFunction.Parametrisations.z₆'_eq_of_mem hs, ← mul_assoc, mul_comm]

/-- Continuity of `s ↦ (s : ℂ) ^ (-4 : ℤ)` on `Ici 1`. -/
public lemma zpow_neg_four_continuousOn :
    ContinuousOn (fun s : ℝ ↦ (s : ℂ) ^ (-4 : ℤ)) (Ici (1 : ℝ)) :=
  Complex.continuous_ofReal.continuousOn.zpow₀ (-4 : ℤ) fun s hs =>
    Or.inl (by exact_mod_cast (lt_of_lt_of_le (by norm_num) hs).ne')

/-- The integrand `gN n r` is a.e. strongly measurable for `μIciOne`. -/
public lemma gN_measurable (n : ℕ) (r : ℝ) : AEStronglyMeasurable (gN n r) μIciOne := by
  have hinv : ContinuousOn (fun s : ℝ ↦ (s : ℂ)⁻¹) (Ici (1 : ℝ)) :=
    Complex.continuous_ofReal.continuousOn.inv₀ fun s hs => by
      exact_mod_cast (lt_of_lt_of_le (by norm_num) hs).ne'
  have hcoeff : ContinuousOn coeff (Ici (1 : ℝ)) :=
    (continuousOn_const.mul (continuousOn_const.add hinv) :
      ContinuousOn (fun s : ℝ ↦ (-π : ℂ) * ((I : ℂ) + (s : ℂ)⁻¹)) (Ici (1 : ℝ))).congr
      fun s _ => by simp [coeff, one_div]
  have hg : ContinuousOn (fun s : ℝ ↦ g r s) (Ici (1 : ℝ)) :=
    (((continuousOn_const.mul φ₀''_I_mul_continuousOn).mul zpow_neg_four_continuousOn).mul
      continuousOn_const).mul <| by
      simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
        (continuousOn_const.mul hinv :
          ContinuousOn (fun s : ℝ ↦ ((-π : ℂ) * (r : ℂ)) * (s : ℂ)⁻¹) (Ici (1 : ℝ))).cexp
  simpa [SpherePacking.Integration.μIciOne] using
    ((by simpa [gN, Pi.mul_def, Pi.pow_def] using (hcoeff.pow n).mul hg :
      ContinuousOn (fun s : ℝ ↦ gN n r s) (Ici (1 : ℝ))).aestronglyMeasurable measurableSet_Ici)

/-- `s ↦ exp (-2πs)` is integrable for `μIciOne`, Lebesgue measure restricted to `Ici 1`. -/
public lemma integrable_exp_neg_two_pi : Integrable (fun s : ℝ ↦ rexp (-(2 * π) * s)) μIciOne := by
  simpa [IntegrableOn, SpherePacking.Integration.μIciOne, mul_assoc, mul_left_comm, mul_comm]
    using
    (MagicFunction.a.IntegralEstimates.I₃.integrableOn_mul_exp_neg_two_pi_mul_exp_neg_pi_div
      (r := (0 : ℝ)) (C₀ := (1 : ℝ)))

/-- For `s ≥ 1`, `exp (-π r / s) ≤ exp (π |r|)`. -/
public lemma exp_neg_pi_mul_div_le_exp_pi_abs (r s : ℝ) (hs : 1 ≤ s) :
    rexp (-π * r / s) ≤ rexp (π * |r|) :=
  Real.exp_le_exp.2 <| by
    have : (-r / s : ℝ) ≤ |r| / s := by
      simpa [abs_div, abs_neg, abs_of_nonneg (zero_le_one.trans hs)] using le_abs_self (-r / s)
    simpa [mul_assoc, mul_left_comm, mul_comm, div_eq_mul_inv] using
      mul_le_mul_of_nonneg_left (this.trans (div_le_self (abs_nonneg r) hs)) Real.pi_pos.le

/-- The integrand `gN n r` is integrable for `μIciOne`. -/
public lemma integrable_gN (n : ℕ) (r : ℝ) : Integrable (gN n r) μIciOne := by
  refine (integrable_exp_neg_two_pi.const_mul ((2 * π) ^ n * (Cφ * rexp (π * |r|)))).mono'
    (gN_measurable (n := n) (r := r)) ?_
  refine (ae_restrict_iff' measurableSet_Ici).2 <| .of_forall fun s hs => ?_
  refine (gN_norm_bound (n := n) (r := r) (s := s) hs).trans ?_
  have hExp : rexp (-π * r / s) ≤ rexp (π * |r|) :=
    exp_neg_pi_mul_div_le_exp_pi_abs (r := r) (s := s) hs
  have hmul := mul_le_mul_of_nonneg_left hExp (show 0 ≤ (2 * π) ^ n * (Cφ * rexp (-2 * π * s)) from
    mul_nonneg (by positivity) (mul_nonneg Cφ_pos.le (Real.exp_pos _).le))
  grind only

/-- The derivative in `r` of `∫ gN n r ∂μIciOne` is `∫ gN (n + 1) r ∂μIciOne`. -/
public lemma hasDerivAt_integral_gN (n : ℕ) (r₀ : ℝ) :
    HasDerivAt (fun r : ℝ ↦ ∫ s, gN n r s ∂μIciOne) (∫ s, gN (n + 1) r₀ s ∂μIciOne) r₀ := by
  let R : ℝ := |r₀| + 1
  let bound : ℝ → ℝ := fun s ↦ (2 * π) ^ (n + 1) * (Cφ * rexp (π * R)) * rexp (-(2 * π) * s)
  have hbound_int : Integrable bound μIciOne := by
    simpa [bound, mul_assoc, mul_left_comm, mul_comm] using
      integrable_exp_neg_two_pi.const_mul ((2 * π) ^ (n + 1) * (Cφ * rexp (π * R)))
  have h_bound :
      ∀ᵐ s ∂μIciOne, ∀ r ∈ Metric.ball r₀ (1 : ℝ), ‖gN (n + 1) r s‖ ≤ bound s := by
    refine (ae_restrict_iff' measurableSet_Ici).2 <| .of_forall fun s hs r hr => ?_
    refine (gN_norm_bound (n := n + 1) (r := r) (s := s) hs).trans ?_
    have hExp : rexp (-π * r / s) ≤ rexp (π * R) :=
      (exp_neg_pi_mul_div_le_exp_pi_abs (r := r) (s := s) hs).trans (Real.exp_le_exp.2
        (mul_le_mul_of_nonneg_left
          (sub_le_iff_le_add'.1 ((abs_sub_abs_le_abs_sub _ _).trans
            ((Real.dist_eq _ _).symm.trans_le (Metric.mem_ball.1 hr).le))) Real.pi_pos.le))
    have hmul := mul_le_mul_of_nonneg_left hExp
      (show 0 ≤ (2 * π) ^ (n + 1) * (Cφ * rexp (-2 * π * s)) from
        mul_nonneg (by positivity) (mul_nonneg Cφ_pos.le (Real.exp_pos _).le))
    grind only
  simpa [SpherePacking.Integration.μIciOne] using
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := μIciOne) (F := fun r s ↦ gN n r s) (x₀ := r₀) (s := Metric.ball r₀ (1 : ℝ))
      (hs := by simpa using Metric.ball_mem_nhds r₀ (by norm_num))
      (hF_meas := Filter.Eventually.of_forall fun r => gN_measurable (n := n) (r := r))
      (hF_int := integrable_gN (n := n) (r := r₀))
      (hF'_meas := gN_measurable (n := n + 1) (r := r₀))
      (h_bound := h_bound) (bound_integrable := hbound_int)
      (h_diff := (ae_restrict_iff' measurableSet_Ici).2 <| .of_forall fun s _ r _ => by
        have hg : HasDerivAt (fun r : ℝ ↦ g r s) (coeff s * g r s) r := by
          simpa [g, show ∀ r : ℝ, cexp ((r : ℂ) * coeff s) =
              cexp ((-π : ℂ) * I * (r : ℂ)) * cexp ((-π : ℂ) * (r : ℂ) / (s : ℂ)) from fun r => by
              rw [← Complex.exp_add]; congr 1; simp [coeff]; ring,
            mul_assoc, mul_left_comm, mul_comm]
            using MathlibExt.RadialSchwartz.hasDerivAt_mul_cexp_ofReal_mul_const
              (a := (-I) * φ₀'' (I * (s : ℂ)) * (s ^ (-4 : ℤ) : ℂ)) (c := coeff s) (x := r)
        simpa [gN, pow_succ, mul_assoc] using hg.const_mul (coeff s ^ n))).2

lemma norm_iteratedDeriv_le (n : ℕ) (x : ℝ) :
    ‖iteratedDeriv n I₁' x‖ ≤
      ∫ s in Ici (1 : ℝ), (2 * π) ^ n * (Cφ * rexp (-2 * π * s) * rexp (-π * x / s)) := calc
    ‖iteratedDeriv n I₁' x‖ ≤ ∫ s in Ici (1 : ℝ), ‖gN n x s‖ := by
      have iteratedDeriv_eq_integral_gN :
          iteratedDeriv n I₁' = fun r : ℝ ↦ ∫ s, gN n r s ∂μIciOne := by
        induction n with
        | zero => funext r; simp [iteratedDeriv_zero, gN, μIciOne, I₁'_eq_integral_Ici_one]
        | succ n ih => funext r; simpa [iteratedDeriv_succ, ih] using
            (hasDerivAt_integral_gN (n := n) (r₀ := r)).deriv
      simpa [iteratedDeriv_eq_integral_gN, SpherePacking.Integration.μIciOne] using
        norm_integral_le_integral_norm (gN n x)
    _ ≤ _ := setIntegral_mono_on
        (by simpa [IntegrableOn, μIciOne] using (integrable_gN (n := n) (r := x)).norm)
        (by simpa [IntegrableOn, mul_assoc, mul_left_comm, mul_comm] using
          ((MagicFunction.a.IntegralEstimates.I₃.integrableOn_mul_exp_neg_two_pi_mul_exp_neg_pi_div
            (r := x) (C₀ := Cφ)).const_mul ((2 * π) ^ n)))
        measurableSet_Ici fun s hs => gN_norm_bound (n := n) (r := x) (s := s) hs

/-- If `u ^ k * exp (-u) ≤ Cpow` for all `u ≥ 0`, then for `x ≥ 0`,
`x ^ k * ∫_{s ≥ 1} exp (-2πs) exp (-πx/s) ≤ (π ^ k)⁻¹ * Cpow * ∫_{s ≥ 1} s ^ k exp (-2πs)`. -/
public lemma xpow_integral_le_of_Cpow (k : ℕ) {Cpow : ℝ}
    (hCpow : ∀ u : ℝ, 0 ≤ u → u ^ k * rexp (-u) ≤ Cpow) :
    ∀ x : ℝ, 0 ≤ x →
      x ^ k * (∫ s in Ici (1 : ℝ), rexp (-2 * π * s) * rexp (-π * x / s)) ≤
        ((π ^ k)⁻¹ * Cpow) * (∫ s in Ici (1 : ℝ), s ^ k * rexp (-2 * π * s)) := fun x hx => by
  let f : ℝ → ℝ := fun s ↦ x ^ k * (rexp (-2 * π * s) * rexp (-π * x / s))
  let g : ℝ → ℝ := fun s ↦ ((π ^ k)⁻¹ * Cpow) * (s ^ k * rexp (-2 * π * s))
  have hf_int : IntegrableOn f (Ici (1 : ℝ)) volume := by
    simpa [f, IntegrableOn, mul_assoc, mul_left_comm, mul_comm] using
      (MagicFunction.a.IntegralEstimates.I₃.integrableOn_mul_exp_neg_two_pi_mul_exp_neg_pi_div
        (r := x) (C₀ := (1 : ℝ))).const_mul (x ^ k)
  have hg_int : IntegrableOn g (Ici (1 : ℝ)) volume := by
    simpa [g, IntegrableOn, mul_assoc, mul_left_comm, mul_comm] using
      ((show IntegrableOn (fun s : ℝ ↦ s ^ k * rexp (-2 * π * s)) (Ici (1 : ℝ)) volume by
        simpa [mul_assoc] using
          MathlibExt.RadialSchwartz.integrableOn_pow_mul_exp_neg_mul_Ici (n := k) (b := 2 * π)
            (by positivity))).const_mul ((π ^ k)⁻¹ * Cpow)
  have hmono : ∀ s ∈ Ici (1 : ℝ), f s ≤ g s := fun s hs => by
    have hs1 : (1 : ℝ) ≤ s := hs
    have hpt : x ^ k * rexp (-π * x / s) ≤ (π ^ k)⁻¹ * Cpow * s ^ k := by
      set u : ℝ := (π * x) / s
      have hxpow : x ^ k = (π ^ k)⁻¹ * s ^ k * u ^ k := by
        simp [show x = u * s / π from Mathlib.Tactic.CancelDenoms.cancel_factors_eq_div
          (id (div_mul_cancel₀ (π * x)
            (lt_of_lt_of_le (by norm_num) hs1).ne').symm) Real.pi_ne_zero,
          mul_pow, div_eq_mul_inv, inv_pow, mul_assoc, mul_left_comm, mul_comm]
      calc x ^ k * rexp (-π * x / s)
          = (π ^ k)⁻¹ * s ^ k * (u ^ k * rexp (-u)) := by
            rw [congrArg rexp (show -π * x / s = -u by ring), hxpow]; ring
        _ ≤ (π ^ k)⁻¹ * s ^ k * Cpow := by
            gcongr; exact hCpow u (div_nonneg (by positivity) (zero_le_one.trans hs1))
        _ = (π ^ k)⁻¹ * Cpow * s ^ k := by ring
    calc f s = rexp (-2 * π * s) * (x ^ k * rexp (-π * x / s)) := by simp [f, mul_assoc, mul_comm]
      _ ≤ rexp (-2 * π * s) * (((π ^ k)⁻¹ * Cpow) * s ^ k) := by gcongr
      _ = g s := by simp [g, mul_assoc, mul_left_comm, mul_comm]
  simpa [show (∫ s in Ici (1 : ℝ), f s) =
      x ^ k * (∫ s in Ici (1 : ℝ), rexp (-2 * π * s) * rexp (-π * x / s)) from
      integral_const_mul (x ^ k) fun a => rexp (-2 * π * a) * rexp (-π * x / a),
    show (∫ s in Ici (1 : ℝ), g s) =
      ((π ^ k)⁻¹ * Cpow) * (∫ s in Ici (1 : ℝ), s ^ k * rexp (-2 * π * s)) from
      integral_const_mul ((π ^ k)⁻¹ * Cpow) fun a => a ^ k * rexp (-2 * π * a),
    mul_assoc, mul_left_comm, mul_comm] using
    setIntegral_mono_on hf_int hg_int measurableSet_Ici hmono

/-- Schwartz-style decay estimate for `RealIntegrals.I₁'`. -/
public theorem decay' : ∀ (k n : ℕ), ∃ C, ∀ (x : ℝ), 0 ≤ x →
    ‖x‖ ^ k * ‖iteratedFDeriv ℝ n I₁' x‖ ≤ C := fun k n => by
  obtain ⟨Cpow, hCpow⟩ :=
    MathlibExt.RadialSchwartz.exists_bound_pow_mul_exp_neg_mul (k := k) (b := 1) one_pos
  simp only [neg_one_mul] at hCpow
  let I : ℝ := ∫ s in Ici (1 : ℝ), s ^ k * rexp (-2 * π * s)
  refine ⟨(2 * π) ^ n * (Cφ * ((π ^ k)⁻¹ * Cpow) * I), fun x hx => ?_⟩
  calc
    ‖x‖ ^ k * ‖iteratedFDeriv ℝ n I₁' x‖
        = x ^ k * ‖iteratedDeriv n I₁' x‖ := by
          simp [Real.norm_of_nonneg hx,
            norm_iteratedFDeriv_eq_norm_iteratedDeriv (𝕜 := ℝ) (n := n) (f := I₁') (x := x)]
    _ ≤ x ^ k * (∫ s in Ici (1:ℝ), (2*π) ^ n * (Cφ * rexp (-2*π*s) * rexp (-π*x/s))) :=
        mul_le_mul_of_nonneg_left (norm_iteratedDeriv_le (n := n) (x := x)) (by positivity)
    _ = ((2*π) ^ n * Cφ) * (x ^ k * (∫ s in Ici (1:ℝ), rexp (-2*π*s) * rexp (-π*x/s))) := by
        rw [show (∫ s in Ici (1:ℝ), (2*π) ^ n * (Cφ * rexp (-2*π*s) * rexp (-π*x/s))) =
          ((2 * π) ^ n * Cφ) * (∫ s in Ici (1:ℝ), rexp (-2*π*s) * rexp (-π*x/s)) by
          simpa [mul_assoc, mul_left_comm, mul_comm] using MeasureTheory.integral_const_mul
            (μ := (volume : Measure ℝ).restrict (Ici (1 : ℝ))) ((2 * π) ^ n * Cφ)
            (fun s : ℝ ↦ rexp (-2 * π * s) * rexp (-π * x / s))]; ring
    _ ≤ ((2 * π) ^ n * Cφ) * (((π ^ k)⁻¹ * Cpow) * I) := mul_le_mul_of_nonneg_left
        (xpow_integral_le_of_Cpow (k := k) (Cpow := Cpow) hCpow x hx)
        (mul_nonneg (by positivity) Cφ_pos.le)
    _ = (2 * π) ^ n * (Cφ * ((π ^ k)⁻¹ * Cpow) * I) := by ring

end

end MagicFunction.a.Schwartz.I1Decay

namespace MagicFunction.a.IntegralEstimates.I₆

open scoped Function UpperHalfPlane Topology Real Complex
open MagicFunction.Parametrisations MagicFunction.a.RealIntegrals MagicFunction.a.RadialFunctions
  MagicFunction.PolyFourierCoeffBound
open Complex Real Set MeasureTheory MeasureTheory.Measure Filter intervalIntegral

variable (r : ℝ)

/-- The integrand on `Ici 1` whose set integral is `I₆'`. -/
@[expose] public noncomputable def g : ℝ → ℝ → ℂ := fun r t ↦ I * φ₀'' (I * t) * cexp (-π * r * t)

/-- Rewrite `I₆' r` as a set integral of `g r` over `Ici 1` (up to the factor `2`). -/
public lemma I₆'_eq_integral_g_Ioo (r : ℝ) : I₆' r = 2 * ∫ t in Ici (1 : ℝ), g r t := by
  simp [I₆'_eq, g]

noncomputable section Schwartz_Decay

open SchwartzMap
open scoped Topology
open SpherePacking.Integration (μIciOne)

/-- The factor `-π t` produced by differentiating the `I₆'` integrand in `r`. -/
@[expose] public def coeff (t : ℝ) : ℂ := (-π * t : ℂ)

/-- The integrand `coeff t ^ n * g r t` of the `n`-th derivative of `I₆'`. -/
@[expose] public def gN (n : ℕ) (r t : ℝ) : ℂ := (coeff t) ^ n * g r t

/-- The `hf` specialising `SmoothIntegralIciOne.gN` to the a-side `gN`. -/
public abbrev hφ : ℝ → ℂ := fun t : ℝ ↦ φ₀'' (I * t)

/-- `gN` agrees with the shared integrand `SmoothIntegralIciOne.gN` for `hφ`. -/
public lemma gN_eq_sharedGN (n : ℕ) (r t : ℝ) :
    gN n r t = SpherePacking.Integration.SmoothIntegralIciOne.gN (hf := hφ) n r t := by
  simp [gN, coeff, SpherePacking.Integration.SmoothIntegralIciOne.gN,
    SpherePacking.Integration.SmoothIntegralIciOne.g,
    SpherePacking.Integration.SmoothIntegralIciOne.coeff, g, hφ,
    mul_left_comm, mul_comm]

lemma coeff_norm_pow_of_nonneg (n : ℕ) {t : ℝ} (ht : 0 ≤ t) : ‖coeff t‖ ^ n = (π * t) ^ n := by
  simp [coeff, abs_of_nonneg Real.pi_pos.le, abs_of_nonneg ht]

/-- The integrand `gN n r` is a.e. strongly measurable on `Ici 1`. -/
public lemma aestronglyMeasurable_gN (n : ℕ) (r : ℝ) :
    AEStronglyMeasurable (gN n r) μIciOne := by
  simpa [gN.eq_unfold, μIciOne, Pi.mul_def, Pi.pow_def] using ContinuousOn.aestronglyMeasurable
    (((by unfold coeff; fun_prop : Continuous coeff).pow n).continuousOn.mul
      ((MagicFunction.a.RealIntegrands.Φ₆_contDiffOn (r := r)).continuousOn.congr fun t ht ↦ by
        dsimp [MagicFunction.a.RealIntegrands.Φ₆, MagicFunction.a.ComplexIntegrands.Φ₆', g]
        rw [z₆'_eq_of_mem ht, show (π : ℂ) * I * (r : ℂ) * (I * (t : ℂ)) = -π * r * t by
          ring_nf; simp [I_sq]]; ac_rfl))
    measurableSet_Ici

/-- A uniform-in-`r` bound on the integrand `g r t` on `Ici 1`. -/
public lemma g_norm_bound_uniform :
    ∃ C₀ > 0, ∀ r : ℝ, ∀ t ∈ Ici (1 : ℝ),
      ‖g r t‖ ≤ C₀ * rexp (-2 * π * t) * rexp (-π * r * t) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := norm_φ₀_le
  refine ⟨C₀, hC₀_pos, fun r t ht ↦ ?_⟩
  have ht1 : (1 : ℝ) ≤ t := ht
  have hpos : 0 < (I * t).im := by simpa using one_pos.trans_le ht1
  rw [show ‖g r t‖ = ‖φ₀'' (I * t)‖ * rexp (-π * r * t) by simp [g, norm_exp]]
  gcongr
  simpa [φ₀'', hpos, one_pos.trans_le ht1] using hC₀ ⟨I * t, hpos⟩ (by simpa using by linarith)

/-- For `r > -2`, the integrand `gN n r` is integrable on `Ici 1`. -/
public lemma integrable_gN (n : ℕ) (r : ℝ) (hr : -2 < r) : Integrable (gN n r) μIciOne := by
  obtain ⟨C₀, -, hC₀⟩ := g_norm_bound_uniform
  let bound : ℝ → ℝ := fun t ↦ (π ^ n) * (t ^ n * rexp (-(π * (r + 2)) * t)) * C₀
  have hbound_int : Integrable bound μIciOne := by
    simpa [bound, mul_assoc, mul_left_comm, mul_comm] using
      (show Integrable (fun t : ℝ ↦ t ^ n * rexp (-(π * (r + 2)) * t)) μIciOne by
        simpa [IntegrableOn, μIciOne] using
          MathlibExt.RadialSchwartz.integrableOn_pow_mul_exp_neg_mul_Ici (n := n)
            (b := π * (r + 2))
            (mul_pos Real.pi_pos (by linarith))).const_mul ((π ^ n) * C₀)
  refine Integrable.mono' hbound_int (aestronglyMeasurable_gN (n := n) (r := r)) <|
    (ae_restrict_iff' measurableSet_Ici).2 <| .of_forall fun t ht ↦ ?_
  have ht0 : 0 ≤ t := zero_le_one.trans ht
  have hcoeff : ‖coeff t‖ ^ n ≤ (π * t) ^ n := by
    simpa using (coeff_norm_pow_of_nonneg (n := n) (t := t) ht0).le
  calc ‖gN n r t‖ = ‖coeff t‖ ^ n * ‖g r t‖ := by simp [gN]
    _ ≤ (π * t) ^ n * (C₀ * rexp (-2 * π * t) * rexp (-π * r * t)) := by gcongr; exact hC₀ r t ht
    _ = bound t := by
      simp only [bound, mul_pow, ← show rexp (-2 * π * t) * rexp (-π * r * t) =
        rexp (-(π * (r + 2)) * t) by rw [← Real.exp_add]; ring_nf]; ring

private lemma hasDerivAt_integral_gN (n : ℕ) (r₀ : ℝ) (hr₀ : -1 < r₀) :
    HasDerivAt (fun r : ℝ ↦ ∫ t in Ici (1 : ℝ), gN n r t)
      (∫ t in Ici (1 : ℝ), gN (n + 1) r₀ t) r₀ := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := g_norm_bound_uniform
  let bound : ℝ → ℝ := fun t ↦ (π ^ (n + 1)) * (t ^ (n + 1) * rexp (-(π * (r₀ + 1)) * t)) * C₀
  have h_bound : ∀ᵐ t ∂μIciOne, ∀ r ∈ Metric.ball r₀ (1 : ℝ), ‖gN (n + 1) r t‖ ≤ bound t := by
    refine (ae_restrict_iff' measurableSet_Ici).2 <| .of_forall fun t ht r hr ↦ ?_
    have ht0 : 0 ≤ t := zero_le_one.trans ht
    have hr_lower : r₀ - 1 ≤ r := by
      nlinarith [abs_lt.1 (by simpa [Metric.mem_ball, dist_eq_norm] using hr : |r - r₀| < 1) |>.1]
    calc ‖gN (n + 1) r t‖ = ‖coeff t‖ ^ (n + 1) * ‖g r t‖ := by simp [gN]
      _ ≤ (π * t) ^ (n + 1) * (C₀ * rexp (-2 * π * t) * rexp (-π * (r₀ - 1) * t)) :=
        mul_le_mul (by simpa using (coeff_norm_pow_of_nonneg (n := n + 1) (t := t) ht0).le)
          (le_mul_of_le_mul_of_nonneg_left (hC₀ r t ht) (Real.exp_le_exp.2 <| by
            simpa [mul_assoc, mul_left_comm, mul_comm, sub_eq_add_neg] using
              mul_le_mul_of_nonpos_left
                (mul_le_mul_of_nonneg_right hr_lower ht0 : (r₀ - 1) * t ≤ r * t)
                (by nlinarith [Real.pi_pos] : (-π : ℝ) ≤ 0)) (by positivity))
          (by positivity) (pow_nonneg (mul_nonneg Real.pi_pos.le ht0) (n + 1))
      _ = bound t := by
        simp only [bound, mul_pow, ← show rexp (-2 * π * t) * rexp (-π * (r₀ - 1) * t) =
          rexp (-(π * (r₀ + 1)) * t) by rw [← Real.exp_add]; ring_nf]; ring
  have bound_integrable : Integrable bound μIciOne := by
    simpa [bound, mul_assoc, mul_left_comm, mul_comm] using
      (show Integrable (fun t : ℝ ↦ t ^ (n + 1) * rexp (-(π * (r₀ + 1)) * t)) μIciOne by
        simpa [IntegrableOn, μIciOne] using
          MathlibExt.RadialSchwartz.integrableOn_pow_mul_exp_neg_mul_Ici (n := n + 1)
            (b := π * (r₀ + 1)) (mul_pos Real.pi_pos (by linarith))).const_mul ((π ^ (n + 1)) * C₀)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μIciOne)
    (F := fun r t ↦ gN n r t) (x₀ := r₀) (s := Metric.ball r₀ (1 : ℝ))
    (hs := by simpa using Metric.ball_mem_nhds r₀ (by norm_num))
    (hF_meas := .of_forall fun r ↦ aestronglyMeasurable_gN (n := n) (r := r))
    (hF_int := integrable_gN (n := n) (r := r₀) (by linarith))
    (hF'_meas := aestronglyMeasurable_gN (n := n + 1) (r := r₀))
    (h_bound := h_bound) (bound_integrable := bound_integrable)
    (h_diff := ae_of_all _ fun t r _ ↦ by
      simpa [gN, show ∀ y : ℝ, g y t = (I * φ₀'' (I * t)) * cexp ((y : ℂ) * coeff t) by
        intro y; simp [g, coeff, mul_left_comm, mul_comm], pow_succ,
        mul_assoc, mul_left_comm, mul_comm] using
        MathlibExt.RadialSchwartz.hasDerivAt_pow_mul_mul_cexp_ofReal_mul_const
          (a := I * φ₀'' (I * t)) (c := coeff t) (n := n) (x := r))).2

/-- The `n`-th iterated derivative of `I₆'` is `2 * ∫ t in Ici 1, gN n r t` for `r > -1`. -/
private lemma iteratedDeriv_I₆'_eq_integral_gN :
    ∀ n : ℕ, ∀ r : ℝ, -1 < r → iteratedDeriv n I₆' r = 2 * ∫ t in Ici (1 : ℝ), gN n r t := by
  intro n
  induction n with
  | zero => intro r _; simp [gN, I₆'_eq_integral_g_Ioo]
  | succ n hn =>
    intro r hr
    calc iteratedDeriv (n + 1) I₆' r
        = deriv (iteratedDeriv n I₆') r := congrFun iteratedDeriv_succ r
      _ = deriv (fun x : ℝ ↦ 2 * ∫ t in Ici (1 : ℝ), gN n x t) r :=
        Filter.EventuallyEq.deriv_eq
          (by filter_upwards [Ioi_mem_nhds hr] with x hx using hn x hx)
      _ = 2 * ∫ t in Ici (1 : ℝ), gN (n + 1) r t :=
        ((hasDerivAt_integral_gN (n := n) (r₀ := r) hr).const_mul (2 : ℂ)).deriv

/-- Pointwise bound `‖gN n r t‖ ≤ B t * rexp (-π r)` for `t ≥ 1`, `r ≥ 0`,
where `B t = C₀ * π^n * t^n * rexp(-2π t)`. -/
private lemma gN_norm_le_B_mul_exp {n : ℕ} {C₀ : ℝ} (hC₀_pos : 0 < C₀) {r t : ℝ}
    (hC₀ : ∀ r : ℝ, ∀ t ∈ Ici (1 : ℝ),
      ‖g r t‖ ≤ C₀ * rexp (-2 * π * t) * rexp (-π * r * t))
    (hr : 0 ≤ r) (ht : t ∈ Ici (1 : ℝ)) :
    ‖gN n r t‖ ≤ (C₀ * (π ^ n) * (t ^ n * rexp (-(2 * π) * t))) * rexp (-π * r) := by
  have ht0 : 0 ≤ t := zero_le_one.trans ht
  calc ‖gN n r t‖ = ‖coeff t‖ ^ n * ‖g r t‖ := by simp [gN]
    _ ≤ ((π ^ n) * (t ^ n)) * (C₀ * rexp (-2 * π * t) * rexp (-π * r)) :=
      mul_le_mul (by simpa [mul_pow] using (coeff_norm_pow_of_nonneg (n := n) (t := t) ht0).le)
        (le_mul_of_le_mul_of_nonneg_left (hC₀ r t ht) (Real.exp_le_exp.2 <| by
          nlinarith [Real.pi_pos, mul_le_mul_of_nonneg_left (ht : (1 : ℝ) ≤ t) hr])
          (by positivity)) (by positivity) (by positivity)
    _ = (C₀ * (π ^ n) * (t ^ n * rexp (-(2 * π) * t))) * rexp (-π * r) := by
      simp [mul_assoc, mul_left_comm, mul_comm]

/-- The majorant `t ↦ C₀ * π^n * t^n * rexp(-2π t)` is integrable on `Ici 1`. -/
public lemma integrableOn_B_const (n : ℕ) (C₀ : ℝ) :
    IntegrableOn (fun t : ℝ ↦ C₀ * (π ^ n) * (t ^ n * rexp (-(2 * π) * t)))
      (Ici (1 : ℝ)) volume := by
  simpa [IntegrableOn, mul_assoc, mul_left_comm, mul_comm] using
    (show IntegrableOn (fun t : ℝ ↦ t ^ n * rexp (-(2 * π) * t)) (Ici (1 : ℝ)) volume by
      simpa using MathlibExt.RadialSchwartz.integrableOn_pow_mul_exp_neg_mul_Ici
        (n := n) (b := 2 * π) (by positivity)).const_mul (C₀ * (π ^ n))

lemma iteratedDeriv_bound (n : ℕ) :
    ∃ C₁ > 0, ∀ r : ℝ, 0 ≤ r → ‖iteratedDeriv n I₆' r‖ ≤ C₁ * rexp (-π * r) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := g_norm_bound_uniform
  let B : ℝ → ℝ := fun t ↦ C₀ * (π ^ n) * (t ^ n * rexp (-(2 * π) * t))
  have hB_int : IntegrableOn B (Ici (1 : ℝ)) volume := integrableOn_B_const n C₀
  let A : ℝ := ∫ t in Ici (1 : ℝ), B t
  have hA_nonneg : 0 ≤ A := MeasureTheory.setIntegral_nonneg measurableSet_Ici
    fun t ht ↦ by have : 0 ≤ t := zero_le_one.trans ht; simp only [B]; positivity
  refine ⟨2 * (A + 1), by nlinarith [hA_nonneg], fun r hr ↦ ?_⟩
  have hr' : (-1 : ℝ) < r := lt_of_lt_of_le (by norm_num) hr
  have hgN_le : ‖∫ t in Ici (1 : ℝ), gN n r t‖ ≤ ∫ t in Ici (1 : ℝ), B t * rexp (-π * r) :=
    (norm_integral_le_integral_norm (gN n r)).trans <| setIntegral_mono_on
      (by simpa [IntegrableOn, μIciOne] using (integrable_gN (n := n) (r := r) (by linarith)).norm)
      (by simpa [IntegrableOn, mul_assoc] using hB_int.mul_const (rexp (-π * r)))
      measurableSet_Ici fun t ht ↦ gN_norm_le_B_mul_exp (n := n) hC₀_pos hC₀ hr ht
  simpa [mul_assoc, mul_left_comm, mul_comm] using calc
    ‖iteratedDeriv n I₆' r‖ = 2 * ‖∫ t in Ici (1 : ℝ), gN n r t‖ := by
      rw [iteratedDeriv_I₆'_eq_integral_gN n r hr']; simp
    _ ≤ 2 * ∫ t in Ici (1 : ℝ), B t * rexp (-π * r) := by gcongr
    _ = 2 * (A * rexp (-π * r)) := by
      rw [MeasureTheory.integral_mul_const (μ := volume.restrict (Ici (1 : ℝ)))]
    _ ≤ (2 * (A + 1)) * rexp (-π * r) := by nlinarith [hA_nonneg, Real.exp_pos (-π * r)]

/-- Schwartz-style decay estimate for `I₆'`. -/
public theorem decay' : ∀ (k n : ℕ), ∃ C, ∀ (x : ℝ), 0 ≤ x →
    ‖x‖ ^ k * ‖iteratedFDeriv ℝ n I₆' x‖ ≤ C := fun k n ↦ by
  simpa using MagicFunction.a.IntegralEstimates.decay_of_bounding_uniform_norm_iteratedDeriv
    (I := I₆') (n := n) (iteratedDeriv_bound (n := n)) k

end Schwartz_Decay

end MagicFunction.a.IntegralEstimates.I₆

end MathlibExt.Geometry.SpherePacking
