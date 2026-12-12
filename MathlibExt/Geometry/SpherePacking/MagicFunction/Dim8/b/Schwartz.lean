/-
Copyright (c) 2025 Sidharth Hariharan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sidharth Hariharan
-/
/-
Attribution and modification notice (Apache License 2.0, Section 4): this file is adapted
from
`SpherePacking/MagicFunction/b/Schwartz/Basic.lean`
in thefundamentaltheor3m/Sphere-Packing-Lean
(https://github.com/thefundamentaltheor3m/Sphere-Packing-Lean) at commit
5df95c5124ba691f0d377dbe8a54d6972276b0ef.
Changes made: ported to Lean 4.36 and Mathlib fc4f59e5; moved the namespaces `MagicFunction` and
`SpherePacking` into `MathlibExt.Geometry.SpherePacking` and the rectangle-deformation lemmas into
`MathlibExt/Analysis/Complex/RectangleDeformation.lean`; adapted the proofs to the current Mathlib
API and replaced helpers by Mathlib or ATLAS declarations;
then renamed, privatized and deduplicated declarations and cited the published sources by
statement number.
-/

module

public import MathlibExt.Analysis.Distribution.RadialSchwartzCutoff
public import MathlibExt.Geometry.SpherePacking.MagicFunction.Dim8.b.PsiBounds
public import MathlibExt.Geometry.SpherePacking.MagicFunction.Measure
import MathlibExt.NumberTheory.ModularForms.SlashGenerators.Generators
public import Mathlib.Analysis.Complex.CauchyIntegral
public import MathlibExt.Analysis.Complex.RectangleDeformation
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Topology.EMetricSpace.Paracompact
public import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# `b` is a Schwartz function

Builds Schwartz functions from the radial integrals `J₁', ..., J₆'` and assembles the
`(-1)`-Fourier eigenfunction `b`. On `ℝ`, radial profiles are only used at `r = ‖x‖^2 ≥ 0`; a
smooth cutoff yields global Schwartz functions on `ℝ` without changing induced functions on `ℝ⁸`.

Also packages the `SmoothJ24Common` skeleton used by `J₂'` and `J₄'`, and the derived
smoothness/decay statements for those two primed profiles.

Also includes the smoothness/decay developments for `J₁'`, `J₅'`, and `J₆'`.

## References

* [Via] M. S. Viazovska, *The sphere packing problem in dimension 8*, Ann. of Math. (2) 185 (2017),
  no. 3, 991–1015, arXiv:1603.04246; equations and propositions are numbered as in the
  Annals version.
-/

open MathlibExt.ThetaConstants MathlibExt.Discriminant MathlibExt.SlashGenerators
  MathlibExt.ImaginaryAxis MathlibExt.QSeries
open MathlibExt.Geometry.SpherePacking.MagicFunction.b

namespace MathlibExt.Geometry.SpherePacking.Integration

noncomputable section

open Complex Real Set MeasureTheory Filter

/-- For $f : \mathbb{R} \to \mathbb{C}$, $n \in \mathbb{N}$ and real $x$, the function
$t \mapsto (-\pi t)^n\, i\, f(t)\, e^{-\pi x t}$: the $n$-th $x$-derivative of the integrand
$i\,f(t)\,e^{-\pi x t}$ of $J_6'$-type integrals. -/
@[expose] public def gN_J6_integrand (f : ℝ → ℂ) (n : ℕ) (x : ℝ) : ℝ → ℂ :=
  fun t : ℝ ↦ ((-Real.pi * t : ℂ) ^ n) *
    ((Complex.I : ℂ) * (f t * cexp ((x : ℂ) * (-Real.pi * t : ℂ))))

/-- Let $f : \mathbb{R} \to \mathbb{C}$ satisfy $\lvert f(t)\rvert \le C e^{-\pi t}$ for some $C$
and all $t \ge 1$, let $n \in \mathbb{N}$ and $x > -1$, and suppose `gN_J6_integrand f n x` is a.e.
strongly measurable on $[1, \infty)$. Then $t \mapsto (-\pi t)^n\, i\, f(t)\, e^{-\pi x t}$ is
integrable on $[1, \infty)$. -/
public lemma integrable_gN_J6 (f : ℝ → ℂ)
    (hBound : ∃ C : ℝ, ∀ t : ℝ, 1 ≤ t → ‖f t‖ ≤ C * Real.exp (-Real.pi * t))
    (n : ℕ) (x : ℝ) (hx : -1 < x)
    (hmeas : AEStronglyMeasurable (gN_J6_integrand f n x)
        ((volume : Measure ℝ).restrict (Ici (1 : ℝ)))) :
    Integrable (gN_J6_integrand f n x) ((volume : Measure ℝ).restrict (Ici (1 : ℝ))) := by
  rcases hBound with ⟨C, hC⟩
  have hC_nonneg : 0 ≤ C :=
    nonneg_of_mul_nonneg_left
      ((norm_nonneg _).trans (by simpa using hC 1 le_rfl : ‖f 1‖ ≤ C * Real.exp (-Real.pi * 1)))
      (by positivity)
  let bound : ℝ → ℝ :=
    fun t ↦ (Real.pi ^ n) * (t ^ n * Real.exp (-(Real.pi * (x + 1)) * t)) * C
  have hbound_int : Integrable bound ((volume : Measure ℝ).restrict (Ici (1 : ℝ))) := by
    simpa [bound, IntegrableOn, mul_assoc, mul_left_comm, mul_comm] using
      (MathlibExt.RadialSchwartz.integrableOn_pow_mul_exp_neg_mul_Ici (n := n) (b
          := Real.pi * (x + 1))
        (mul_pos Real.pi_pos (by linarith))).const_mul ((Real.pi ^ n) * C)
  refine Integrable.mono' hbound_int hmeas ?_
  refine (ae_restrict_iff' measurableSet_Ici).2 <| .of_forall fun t ht ↦ ?_
  have ht0 : 0 ≤ t := le_trans zero_le_one ht
  calc
    ‖gN_J6_integrand f n x t‖
        = (Real.pi * t) ^ n * (‖f t‖ * Real.exp (-Real.pi * x * t)) := by
          simp [gN_J6_integrand, norm_pow, Complex.norm_exp, Real.norm_eq_abs,
            abs_of_pos Real.pi_pos, abs_of_nonneg ht0, mul_left_comm, mul_comm]
    _ ≤ (Real.pi * t) ^ n * ((C * Real.exp (-Real.pi * t)) * Real.exp (-Real.pi * x * t)) := by
          gcongr; exact hC t ht
    _ = bound t := by
          change (Real.pi * t) ^ n * ((C * Real.exp (-Real.pi * t)) * Real.exp (-Real.pi * x * t)) =
            (Real.pi ^ n) * (t ^ n * Real.exp (-(Real.pi * (x + 1)) * t)) * C
          rw [show (-(Real.pi * (x + 1)) * t) = (-Real.pi * t) + (-Real.pi * x * t) by ring,
            Real.exp_add]; ring

end

end MathlibExt.Geometry.SpherePacking.Integration

namespace MathlibExt.Geometry.SpherePacking.MagicFunction.b.Schwartz.J6Smooth

noncomputable section

open scoped Topology ContDiff
open Complex Real Set MeasureTheory Filter
  MathlibExt.Geometry.SpherePacking.MagicFunction.Parametrisations
  MathlibExt.Geometry.SpherePacking.MagicFunction.b.RealIntegrals
  MathlibExt.Geometry.SpherePacking.MagicFunction.b.PsiBounds
  MathlibExt.Geometry.SpherePacking.MagicFunction.b.PsiBounds.PsiExpBounds
  MathlibExt.RadialSchwartz MathlibExt.Geometry.SpherePacking.Integration

def s : Set ℝ := Ioi (-1 : ℝ)

abbrev coeff (t : ℝ) : ℂ := SmoothIntegralIciOne.coeff t
abbrev g (x t : ℝ) : ℂ := SmoothIntegralIciOne.g (hf := ψS.resToImagAxis) x t
abbrev gN (n : ℕ) (x t : ℝ) : ℂ := SmoothIntegralIciOne.gN (hf := ψS.resToImagAxis) n x t

lemma gN_measurable (n : ℕ) (x : ℝ) : AEStronglyMeasurable (gN n x) (μIciOne) := by
  have hcoeff : Continuous coeff := by unfold coeff SmoothIntegralIciOne.coeff; fun_prop
  have hψ := Function.continuousOn_resToImagAxis_Ici_one_of (F := ψS) continuous_ψS
  refine (ContinuousOn.aestronglyMeasurable (μ := (volume : Measure ℝ))
    (s := Ici (1 : ℝ)) ?_ measurableSet_Ici).mono_measure (by simp [μIciOne])
  exact (hcoeff.pow n).continuousOn.mul
    (continuousOn_const.mul (hψ.mul ((continuous_const.mul hcoeff).cexp).continuousOn))

lemma gN_integrable (n : ℕ) (x : ℝ) (hx : x ∈ s) : Integrable (gN n x) μIciOne := by
  exact
    (integrable_gN_J6 (f := ψS.resToImagAxis)
      (hBound := exists_bound_norm_ψS_resToImagAxis_exp_Ici_one)
      (n := n) (x := x) hx (hmeas := gN_measurable (n := n) (x := x)))

def F (n : ℕ) (x : ℝ) : ℂ := ∫ t in Ici (1 : ℝ), gN n x t

/-- `G` incorporates the outer `-2` factor from the definition of `J₆'`. -/
def G (n : ℕ) (x : ℝ) : ℂ := (-2 : ℂ) * F n x

lemma hasDerivAt_F (n : ℕ) (x : ℝ) (hx : x ∈ s) :
    HasDerivAt (fun y : ℝ => F n y) (F (n + 1) x) x := by
  exact
    (SmoothIntegralIciOne.hasDerivAt_integral_gN
      (hf := ψS.resToImagAxis) (shift := (1 : ℝ))
      (exists_bound_norm_hf := by
        simpa [one_mul, mul_assoc] using exists_bound_norm_ψS_resToImagAxis_exp_Ici_one)
      (gN_measurable := fun n x => gN_measurable (n := n) (x := x))
      (n := n) (x := x) hx (hF_int := gN_integrable (n := n) (x := x) hx))

lemma iteratedDeriv_G_eq : ∀ n m : ℕ, Set.EqOn (iteratedDeriv n (G m)) (G (n + m)) s := fun n => by
  induction n with
  | zero => intro m x _; simp [iteratedDeriv_zero]
  | succ n ih =>
      intro m x hx
      have hEq : iteratedDeriv n (G m) =ᶠ[𝓝 x] G (n + m) := by
        filter_upwards [(isOpen_Ioi (a := (-1 : ℝ))).mem_nhds hx] with y hy using ih (m := m) hy
      simpa [iteratedDeriv_succ, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
        (Filter.EventuallyEq.deriv_eq hEq).trans
          ((by simpa [G] using (hasDerivAt_F (n := n + m) (x := x) hx).const_mul (-2 : ℂ) :
            HasDerivAt (fun y : ℝ => G (n + m) y) (G (n + m + 1) x) x).deriv)

private lemma J₆'_eq_G0 (x : ℝ) : RealIntegrals.J₆' x = G 0 x := by
  have hint : (∫ t in Ici (1 : ℝ),
          (Complex.I : ℂ) * ψS' (z₆' t) * cexp (π * (Complex.I : ℂ) * x * (z₆' t))) =
        ∫ t in Ici (1 : ℝ), g x t := by
    refine integral_congr_ae <| (ae_restrict_iff' measurableSet_Ici).2 <| .of_forall fun t ht => ?_
    have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) ht
    have hz : z₆' t = (Complex.I : ℂ) * t := z₆'_eq_of_mem ht
    dsimp
    rw [show ψS' (z₆' t) = ψS.resToImagAxis t by
      simp [ψS', Function.resToImagAxis, hz, ht0, mul_comm],
      show cexp ((π : ℂ) * (Complex.I : ℂ) * (x : ℂ) * (z₆' t)) = cexp ((x : ℂ) * coeff t) from
        congrArg cexp (by simp [coeff, SmoothIntegralIciOne.coeff, hz]; ring_nf; simp)]
    simp [g, SmoothIntegralIciOne.g, Function.resToImagAxis, mul_assoc]
  simpa [G, F, gN, SmoothIntegralIciOne.gN, g, RealIntegrals.J₆', mul_assoc, mul_left_comm,
    mul_comm] using congrArg (fun J : ℂ => (-2 : ℂ) * J) hint

/-- The integral $J_6'$ (`RealIntegrals.J₆'`) is $C^\infty$ on the open half-line $(-1, \infty)$. -/
public theorem contDiffOn_J₆'_Ioi_neg1 :
    ContDiffOn ℝ ∞ RealIntegrals.J₆' (Ioi (-1 : ℝ)) :=
  (by exact contDiffOn_const.mul (by simpa using
      (MathlibExt.contDiffOn_infty_of_hasDerivAt_succ (F := F) (s := s) isOpen_Ioi
        (fun n x hx => by simpa using (hasDerivAt_F (n := n) (x := x) hx)) 0)) :
    ContDiffOn ℝ ∞ (G 0) s).congr (fun x _ => J₆'_eq_G0 x)

/-- Pointwise a.e. bound on `‖gN n x t‖` for the `J₆'`-integral on `[1, ∞)`. -/
private lemma decay_J₆'_norm_gN_bound (n : ℕ) {x : ℝ} (hx : 0 ≤ x) {Cψ : ℝ} (hCψ0 : 0 ≤ Cψ)
    (hCψ : ∀ t : ℝ, 1 ≤ t → ‖ψS.resToImagAxis t‖ ≤ Cψ * Real.exp (-Real.pi * t)) :
    ∀ᵐ t ∂μIciOne, ‖gN n x t‖ ≤
      ((Real.pi ^ n) * (t ^ n * Real.exp (-Real.pi * t)) * Cψ) * Real.exp (-Real.pi * x) :=
  (ae_restrict_iff' (μ := (volume : Measure ℝ)) measurableSet_Ici).2 <|
    .of_forall fun t ht => by
  have ht0 : 0 ≤ t := le_trans (by norm_num : (0 : ℝ) ≤ 1) ht
  have hxexp : Real.exp (-Real.pi * x * t) ≤ Real.exp (-Real.pi * x) := by
    simpa [mul_assoc, mul_left_comm, mul_comm] using
      Real.exp_le_exp.2 (neg_le_neg (le_mul_of_one_le_right
        (mul_nonneg Real.pi_pos.le hx) ht))
  calc
    ‖gN n x t‖ = ‖coeff t‖ ^ n * ‖g x t‖ := by
          simp [gN, SmoothIntegralIciOne.gN, g, coeff, norm_pow]
    _ ≤ (Real.pi * t) ^ n * (‖ψS.resToImagAxis t‖ * Real.exp (-Real.pi * x * t)) := by
          gcongr ?_ * ?_
          · simp [coeff, SmoothIntegralIciOne.coeff_norm (t := t) ht]
          · simpa [g] using SmoothIntegralIciOne.g_norm_bound
              (hf := ψS.resToImagAxis) (x := x) (t := t)
    _ ≤ (Real.pi * t) ^ n * ((Cψ * Real.exp (-Real.pi * t)) * Real.exp (-Real.pi * x)) := by
          gcongr; exact hCψ t ht
    _ = ((Real.pi ^ n) * (t ^ n * Real.exp (-Real.pi * t)) * Cψ) *
          Real.exp (-Real.pi * x) := by ring

/-- For `0 ≤ x`, the iterated derivative of `J₆'` equals `G n x`. -/
private lemma iteratedDeriv_J₆'_eq_G {n : ℕ} {x : ℝ} (hx : 0 ≤ x) :
    iteratedDeriv n RealIntegrals.J₆' x = G n x := by
  simpa [show RealIntegrals.J₆' = G 0 from funext J₆'_eq_G0] using
    (iteratedDeriv_G_eq (n := n) (m := 0)) (lt_of_lt_of_le (by norm_num) hx : x ∈ s)

/-- `G n x` is bounded by `2 * Kn * exp(-πx)` where
`Kn := ∫ π^n * (t^n * exp(-πt)) * Cψ ∂μIciOne`. -/
private lemma decay_J₆'_G_norm_bound (n : ℕ) {x : ℝ} (hx : 0 ≤ x) {Cψ : ℝ} (hCψ0 : 0 ≤ Cψ)
    (hCψ : ∀ t : ℝ, 1 ≤ t → ‖ψS.resToImagAxis t‖ ≤ Cψ * Real.exp (-Real.pi * t)) :
    ‖G n x‖ ≤
      2 * (∫ t, (Real.pi ^ n) * (t ^ n * Real.exp (-Real.pi * t)) * Cψ ∂μIciOne) *
        Real.exp (-Real.pi * x) := by
  set bound : ℝ → ℝ := fun t ↦ (Real.pi ^ n) * (t ^ n * Real.exp (-Real.pi * t)) * Cψ with hbnd
  have hbound_int : Integrable bound μIciOne := by
    simpa [bound, mul_assoc, mul_left_comm, mul_comm, IntegrableOn, μIciOne] using
      (MathlibExt.RadialSchwartz.integrableOn_pow_mul_exp_neg_mul_Ici (n := n) (b := Real.pi)
        Real.pi_pos).const_mul ((Real.pi ^ n) * Cψ)
  have hFn : ‖F n x‖ ≤ (∫ t, bound t ∂μIciOne) * Real.exp (-Real.pi * x) := calc
    ‖F n x‖ ≤ ∫ t, ‖gN n x t‖ ∂μIciOne := by
          simpa [show F n x = ∫ t, gN n x t ∂μIciOne by simp [F, μIciOne]] using
            (norm_integral_le_integral_norm (μ := μIciOne) (f := gN n x))
    _ ≤ ∫ t, bound t * Real.exp (-Real.pi * x) ∂μIciOne :=
          integral_mono_of_nonneg (Eventually.of_forall fun t => norm_nonneg (gN n x t))
            (by simpa [mul_assoc, mul_left_comm, mul_comm] using
              hbound_int.mul_const (Real.exp (-Real.pi * x)))
            (decay_J₆'_norm_gN_bound n hx hCψ0 hCψ)
    _ = (∫ t, bound t ∂μIciOne) * Real.exp (-Real.pi * x) :=
          integral_mul_const (μ := μIciOne) (r := Real.exp (-Real.pi * x)) (f := bound)
  calc ‖G n x‖
      ≤ 2 * ((∫ t, bound t ∂μIciOne) * Real.exp (-Real.pi * x)) := by
        simpa [G, norm_mul, mul_assoc] using
          mul_le_mul_of_nonneg_left hFn (by positivity : (0 : ℝ) ≤ 2)
    _ = 2 * (∫ t, bound t ∂μIciOne) * Real.exp (-Real.pi * x) := by ring

/-- Schwartz-type decay of the integral $J_6'$ (`RealIntegrals.J₆'`) on $[0, \infty)$: for all
$k, n \in \mathbb{N}$ there is $C$ with $x^k\,\lVert D^n J_6'(x)\rVert \le C$ for all real
$x \ge 0$, where $D^n$ is the $n$-th iterated Fréchet derivative. -/
public theorem decay_J₆' : ∀ (k n : ℕ),
    ∃ C, ∀ x : ℝ, 0 ≤ x → ‖x‖ ^ k * ‖iteratedFDeriv ℝ n RealIntegrals.J₆' x‖ ≤ C := fun k n => by
  obtain ⟨B, hB⟩ :=
    MathlibExt.RadialSchwartz.exists_bound_pow_mul_exp_neg_mul (k := k) (b := Real.pi) Real.pi_pos
  obtain ⟨Cψ, hCψ⟩ := exists_bound_norm_ψS_resToImagAxis_exp_Ici_one
  have hCψ0 : 0 ≤ Cψ := nonneg_of_mul_nonneg_left
      ((norm_nonneg _).trans (by simpa using hCψ 1 le_rfl : ‖ψS.resToImagAxis 1‖ ≤ Cψ * Real.exp
          (-Real.pi * (1 : ℝ)))) (by positivity)
  set Kn : ℝ := ∫ t, (Real.pi ^ n) * (t ^ n * Real.exp (-Real.pi * t)) * Cψ ∂μIciOne with hKn
  have hKn_nonneg : 0 ≤ Kn := integral_nonneg_of_ae <|
    (ae_restrict_iff' (μ := (volume : Measure ℝ)) measurableSet_Ici).2 <| .of_forall fun t ht => by
      have : 0 ≤ t := zero_le_one.trans ht; positivity
  refine ⟨2 * Kn * B, fun x hx => ?_⟩
  calc
    ‖x‖ ^ k * ‖iteratedFDeriv ℝ n RealIntegrals.J₆' x‖
        = x ^ k * ‖G n x‖ := by
          simp [Real.norm_of_nonneg hx, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
            iteratedDeriv_J₆'_eq_G hx]
    _ ≤ x ^ k * (2 * Kn * Real.exp (-Real.pi * x)) := by
          gcongr; exact decay_J₆'_G_norm_bound n hx hCψ0 hCψ
    _ = (2 * Kn) * (x ^ k * Real.exp (-Real.pi * x)) := by ring
    _ ≤ (2 * Kn) * B :=
      mul_le_mul_of_nonneg_left (hB x hx) (by positivity)

end

end MathlibExt.Geometry.SpherePacking.MagicFunction.b.Schwartz.J6Smooth

/-! ## Common skeleton for `J₁'` and `J₅'` smoothness/decay

Both `J₁'` and `J₅'` are obtained as `c · ∫₀¹ I · ψ(z t) · exp(π · I · x · z t) dt` for the
parametrisations `z₁'` / `z₅'` and Schwartz-side functions `ψT'` / `ψI'`. The shared structure
(coefficient, gN, dominated differentiation, polynomial-times-exponential decay) is packaged here
and reused by `J1Smooth` and `J5Smooth` below. -/
namespace MathlibExt.Geometry.SpherePacking.MagicFunction.b.Schwartz.SmoothJ15Common

noncomputable section

open scoped Interval Topology UpperHalfPlane
open Complex Real Set MeasureTheory Filter intervalIntegral
open MathlibExt.Geometry.SpherePacking.MagicFunction.Parametrisations
  MathlibExt.Geometry.SpherePacking.MagicFunction.b.RealIntegrals
  MathlibExt.Geometry.SpherePacking.MagicFunction.b.PsiBounds
  MathlibExt.Geometry.SpherePacking.Integration
  MathlibExt.Geometry.SpherePacking.Integration.DifferentiationUnderIntegral
  MathlibExt.RadialSchwartz

/-- For $z : \mathbb{R} \to \mathbb{C}$, the function $t \mapsto \pi i\, z(t)$, the coefficient of
$x$ in the exponent of the $J_1'$ and $J_5'$ integrands $i\,\psi(z(t))\,e^{\pi i x z(t)}$. -/
@[expose] public def coeff (z : ℝ → ℂ) : ℝ → ℂ := fun t : ℝ ↦ ((π : ℂ) * Complex.I) * z t

/-- For $\psi : \mathbb{C} \to \mathbb{C}$ and $z : \mathbb{R} \to \mathbb{C}$, the function
$t \mapsto i\,\psi(z(t))$, the factor of the $J_1'$ and $J_5'$ integrands that does not depend on
$x$. -/
@[expose] public def hf (ψ : ℂ → ℂ) (z : ℝ → ℂ) : ℝ → ℂ :=
  fun t : ℝ ↦ (Complex.I : ℂ) * ψ (z t)

/-- For $\psi : \mathbb{C} \to \mathbb{C}$, $z : \mathbb{R} \to \mathbb{C}$, $n \in \mathbb{N}$ and
real $x$, $t$, the value $(\pi i\, z(t))^n\, i\,\psi(z(t))\, e^{\pi i x z(t)}$: the $n$-th
$x$-derivative of the integrand $i\,\psi(z(t))\,e^{\pi i x z(t)}$ of the $J_1'$/$J_5'$ family. -/
@[expose] public def gN (ψ : ℂ → ℂ) (z : ℝ → ℂ) (n : ℕ) (x t : ℝ) : ℂ :=
  DifferentiationUnderIntegral.gN (coeff := coeff z) (hf := hf ψ z) n x t

/-- For $\psi : \mathbb{C} \to \mathbb{C}$, $z : \mathbb{R} \to \mathbb{C}$, $n \in \mathbb{N}$ and
real $x$, the integral over $(0, 1)$ of
$t \mapsto (\pi i\, z(t))^n\, i\,\psi(z(t))\, e^{\pi i x z(t)}$ (a Bochner integral, so $0$ when the
integrand is not integrable). -/
@[expose] public def I (ψ : ℂ → ℂ) (z : ℝ → ℂ) (n : ℕ) (x : ℝ) : ℂ :=
  ∫ t, gN ψ z n x t ∂μIoo01

/-- If $\lvert z(t)\rvert \le 2$ for all real $t$, then $\lvert \pi i\, z(t)\rvert \le 2\pi$ for all
real $t$. -/
public lemma coeff_norm_le {z : ℝ → ℂ} (hnorm : ∀ t : ℝ, ‖z t‖ ≤ 2) (t : ℝ) :
    ‖coeff z t‖ ≤ 2 * π := by
  simpa [coeff, mul_assoc, abs_of_nonneg Real.pi_pos.le, mul_comm] using
    mul_le_mul_of_nonneg_left (hnorm t) Real.pi_pos.le

/-- If $z : \mathbb{R} \to \mathbb{C}$ is continuous, then so is $t \mapsto \pi i\, z(t)$. -/
public lemma continuous_coeff {z : ℝ → ℂ} (hz : Continuous z) : Continuous (coeff z) := by
  unfold coeff; fun_prop

/-- If $t \mapsto \psi(z(t))$ is continuous on $(0, 1)$, then so is $t \mapsto i\,\psi(z(t))$. -/
public lemma continuousOn_hf {ψ : ℂ → ℂ} {z : ℝ → ℂ}
    (hψz : ContinuousOn (fun t : ℝ => ψ (z t)) (Ioo (0 : ℝ) 1)) :
    ContinuousOn (hf ψ z) (Ioo (0 : ℝ) 1) := by
  exact continuousOn_const.mul hψz

/-- If $\lvert \psi(z(t))\rvert \le M$ for some $M$ and all $t \in (0, 1)$, then there is $M'$ with
$\lvert i\,\psi(z(t))\rvert \le M'$ for all $t \in (0, 1)$. -/
public lemma exists_bound_norm_hf {ψ : ℂ → ℂ} {z : ℝ → ℂ}
    (hBound : ∃ M, ∀ t ∈ Ioo (0 : ℝ) 1, ‖ψ (z t)‖ ≤ M) :
    ∃ M, ∀ t ∈ Ioo (0 : ℝ) 1, ‖hf ψ z t‖ ≤ M :=
  hBound.imp fun _ hM t ht => by simpa [hf] using hM t ht

/-- Differentiation under the integral sign: let $\psi : \mathbb{C} \to \mathbb{C}$ and
$z : \mathbb{R} \to \mathbb{C}$, with $t \mapsto \psi(z(t))$ continuous and bounded on $(0, 1)$, $z$
continuous and $\lvert z(t)\rvert \le 2$ for all real $t$. Write
$I_n(x) = \int_{(0, 1)} (\pi i\, z(t))^n\, i\,\psi(z(t))\, e^{\pi i x z(t)}\,dt$ (`I ψ z n x`). Then
for every $n \in \mathbb{N}$ and real $x_0$, $x \mapsto I_n(x)$ has derivative $I_{n+1}(x_0)$ at
$x_0$. -/
public lemma hasDerivAt_integral_gN {ψ : ℂ → ℂ} {z : ℝ → ℂ}
    (hψz : ContinuousOn (fun t : ℝ => ψ (z t)) (Ioo (0 : ℝ) 1)) (hz : Continuous z)
    (hBound : ∃ M, ∀ t ∈ Ioo (0 : ℝ) 1, ‖ψ (z t)‖ ≤ M) (hnorm : ∀ t : ℝ, ‖z t‖ ≤ 2)
    (n : ℕ) (x₀ : ℝ) :
    HasDerivAt (fun x : ℝ ↦ I ψ z n x) (I ψ z (n + 1) x₀) x₀ := by
  simpa [I, μIoo01, gN] using
    DifferentiationUnderIntegral.hasDerivAt_integral_gN_Ioo (coeff := coeff z) (hf := hf ψ z)
      (continuousOn_hf hψz) (continuous_coeff hz) (exists_bound_norm_hf hBound)
      (coeff_norm_le hnorm) n x₀

/-- Pointwise a.e. decay bound for the `J₁'/J₅'` integrand: each term decays like
`((2π)ⁿ · Cψ · t²) · exp(-2π√x)`. -/
lemma decay_norm_gN_bound {ψ : ℂ → ℂ} {z : ℝ → ℂ} (hnorm : ∀ t : ℝ, ‖z t‖ ≤ 2)
    (him_eq : ∀ t ∈ Ioo (0 : ℝ) 1, (z t).im = t)
    (hψEq : ∀ t : ℝ, t ∈ Ioc (0 : ℝ) 1 →
      ψ (z t) = ψS.resToImagAxis (1 / t) * ((Complex.I : ℂ) * (t : ℂ)) ^ (2 : ℕ))
    (n : ℕ) {x : ℝ} (hx : 0 ≤ x) {Cψ : ℝ} (hCψ0 : 0 ≤ Cψ)
    (hCψ : ∀ t : ℝ, 1 ≤ t → ‖ψS.resToImagAxis t‖ ≤ Cψ * Real.exp (-Real.pi * t)) :
    ∀ᵐ t ∂μIoo01, ‖gN ψ z n x t‖ ≤
      (((2 * Real.pi) ^ n) * Cψ * t ^ 2) * Real.exp (-2 * Real.pi * Real.sqrt x) := by
  filter_upwards [ae_mem_Ioo01_muIoo01] with t ht
  have hcexp : ‖cexp ((x : ℂ) * coeff z t)‖ = Real.exp (-Real.pi * x * t) := by
    simpa using norm_cexp_ofReal_mul_coeff_of_coeff_re (coeff := coeff z) (x := x) (t := t)
      (show (coeff z t).re = -Real.pi * t by
        simp [coeff, Complex.mul_re, him_eq t ht, mul_assoc])
  exact le_mul_of_le_mul_of_nonneg_left
    (by exact
        norm_gN_le_bound_mul_exp (coeff := coeff z) (ψ := ψ) (z := z) (n := n) (Cψ := Cψ)
          (x := x) (t := t) hCψ0
          (pow_le_pow_left₀ (norm_nonneg _) (coeff_norm_le hnorm t) n)
          (by simpa using
            (MagicFunction.norm_modular_rewrite_Ioc_exp_bound (k := 2) (Cψ := Cψ) (ψS := ψS)
              (ψZ := ψ) (z := z) (hCψ := hCψ) (hEq := hψEq) (t := t)
              ⟨ht.1, le_of_lt ht.2⟩))
          hcexp :
      ‖gN ψ z n x t‖ ≤ ((2 * Real.pi) ^ n * Cψ * t ^ 2) *
        (Real.exp (-Real.pi * (1 / t)) * Real.exp (-Real.pi * x * t)))
    (by simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
      exp_neg_pi_div_mul_exp_neg_pi_mul_le (x := x) (t := t) hx ht.1 :
      Real.exp (-Real.pi * (1 / t)) * Real.exp (-Real.pi * x * t) ≤
        Real.exp (-2 * Real.pi * Real.sqrt x))
    (by positivity [hCψ0])

/-- Let $\psi : \mathbb{C} \to \mathbb{C}$ and $z : \mathbb{R} \to \mathbb{C}$, with
$t \mapsto \psi(z(t))$ continuous and bounded on $(0, 1)$, $z$ continuous and
$\lvert z(t)\rvert \le 2$ for all real $t$. If
$f(x) = c \int_{(0, 1)} i\,\psi(z(t))\, e^{\pi i x z(t)}\,dt$ for all real $x$, with
$c \in \mathbb{C}$, then $f : \mathbb{R} \to \mathbb{C}$ is $C^\infty$. -/
public theorem contDiff_of_eq_I0_smul {ψ : ℂ → ℂ} {z : ℝ → ℂ} {c : ℂ} {f : ℝ → ℂ}
    (hψz : ContinuousOn (fun t : ℝ => ψ (z t)) (Ioo (0 : ℝ) 1)) (hz : Continuous z)
    (hBound : ∃ M, ∀ t ∈ Ioo (0 : ℝ) 1, ‖ψ (z t)‖ ≤ M) (hnorm : ∀ t : ℝ, ‖z t‖ ≤ 2)
    (hfEq : f = fun x : ℝ ↦ c * I ψ z 0 x) :
    ContDiff ℝ (⊤ : ℕ∞) f := by
  rw [hfEq]
  exact contDiff_const.mul (contDiff_of_hasDerivAt_succ (I := I ψ z) (fun n x => by
    simpa using hasDerivAt_integral_gN hψz hz hBound hnorm (n := n) (x₀ := x)))

/-- Let $\psi : \mathbb{C} \to \mathbb{C}$ and $z : \mathbb{R} \to \mathbb{C}$, with
$t \mapsto \psi(z(t))$ continuous and bounded on $(0, 1)$, $z$ continuous, $\lvert z(t)\rvert \le 2$
for all real $t$, $\operatorname{Im} z(t) = t$ for $t \in (0, 1)$, and
$\psi(z(t)) = \psi_S(i/t)\,(it)^2$ for $t \in (0, 1]$, with $\psi_S$ the function `ψS`. If
$f(x) = c \int_{(0, 1)} i\,\psi(z(t))\, e^{\pi i x z(t)}\,dt$ for all real $x$, with
$c \in \mathbb{C}$, then for all $k, n \in \mathbb{N}$ there is $C$ with
$x^k\,\lVert D^n f(x)\rVert \le C$ for all real $x \ge 0$, where $D^n$ is the $n$-th iterated
Fréchet derivative. -/
public theorem decay_of_eq_I0_smul {ψ : ℂ → ℂ} {z : ℝ → ℂ} (c : ℂ) {f : ℝ → ℂ}
    (hψz : ContinuousOn (fun t : ℝ => ψ (z t)) (Ioo (0 : ℝ) 1)) (hz : Continuous z)
    (hBound : ∃ M, ∀ t ∈ Ioo (0 : ℝ) 1, ‖ψ (z t)‖ ≤ M) (hnorm : ∀ t : ℝ, ‖z t‖ ≤ 2)
    (him_eq : ∀ t ∈ Ioo (0 : ℝ) 1, (z t).im = t)
    (hψEq : ∀ t : ℝ, t ∈ Ioc (0 : ℝ) 1 →
      ψ (z t) = ψS.resToImagAxis (1 / t) * ((Complex.I : ℂ) * (t : ℂ)) ^ (2 : ℕ))
    (hfEq : f = fun x : ℝ ↦ c * I ψ z 0 x) :
    ∀ (k n : ℕ), ∃ C, ∀ x : ℝ, 0 ≤ x → ‖x‖ ^ k * ‖iteratedFDeriv ℝ n f x‖ ≤ C := fun k n => by
  obtain ⟨B, hB⟩ := exists_bound_pow_mul_exp_neg_mul_sqrt k (b := 2*π) (by positivity)
  obtain ⟨Cψ, hCψ⟩ :=
    MagicFunction.b.PsiBounds.PsiExpBounds.exists_bound_norm_ψS_resToImagAxis_exp_Ici_one
  have hCψ0 : 0 ≤ Cψ :=
    nonneg_of_mul_nonneg_left
      ((norm_nonneg _).trans (by simpa using hCψ 1 le_rfl : ‖ψS.resToImagAxis 1‖ ≤ Cψ * Real.exp
          (-Real.pi * (1 : ℝ)))) (by positivity)
  let bound : ℝ → ℝ := fun t ↦ ((2 * Real.pi) ^ n) * Cψ * t ^ 2
  have hbound_int : Integrable bound μIoo01 := by
    simpa [bound, μIoo01, mul_assoc, mul_left_comm, mul_comm] using
      (integrable_const_mul_pow_muIoo01 (((2 * Real.pi) ^ n) * Cψ) 2 (by positivity [hCψ0]))
  let Kn : ℝ := ∫ t, bound t ∂μIoo01
  have hKn_nonneg : 0 ≤ Kn := by
    refine integral_nonneg_of_ae <| ?_
    filter_upwards [ae_mem_Ioo01_muIoo01] with t ht
    exact mul_nonneg (by positivity [hCψ0]) (pow_nonneg ht.1.le _)
  refine ⟨‖c‖ * Kn * B, fun x hx => ?_⟩
  have hIn : ‖I ψ z n x‖ ≤ Kn * Real.exp (-2 * Real.pi * Real.sqrt x) := by
    simpa [I, Kn] using
      (norm_integral_le_integral_bound_mul_const (μ := μIoo01) (f := gN ψ z n x) (bound := bound)
        (E := Real.exp (-2 * Real.pi * Real.sqrt x)) (hbound_int := hbound_int)
        (decay_norm_gN_bound hnorm him_eq hψEq n hx hCψ0 hCψ))
  have hiter : iteratedDeriv n f x = c * I ψ z n x := by
    rw [show f = (c : ℂ) • (fun y : ℝ => I ψ z 0 y) from
      hfEq.trans (funext fun y => by simp [Pi.smul_apply, smul_eq_mul])]
    simp [iteratedDeriv_eq_of_hasDerivAt_succ (I := I ψ z)
      (fun m y => by simpa using hasDerivAt_integral_gN hψz hz hBound hnorm (n := m) (x₀ := y)) n,
      smul_eq_mul]
  calc ‖x‖ ^ k * ‖iteratedFDeriv ℝ n f x‖
      = x ^ k * (‖c‖ * ‖I ψ z n x‖) := by
        rw [Real.norm_eq_abs, abs_of_nonneg hx, norm_iteratedFDeriv_eq_norm_iteratedDeriv, hiter,
          norm_mul]
    _ ≤ x ^ k * (‖c‖ * (Kn * Real.exp (-2 * Real.pi * Real.sqrt x))) := by gcongr
    _ = (‖c‖ * Kn) * (x ^ k * Real.exp (-2 * Real.pi * Real.sqrt x)) := by ring
    _ ≤ (‖c‖ * Kn) * B := mul_le_mul_of_nonneg_left (by simpa [mul_assoc] using hB x hx)
        (mul_nonneg (norm_nonneg _) hKn_nonneg)
    _ = ‖c‖ * Kn * B := by ring

end

end MathlibExt.Geometry.SpherePacking.MagicFunction.b.Schwartz.SmoothJ15Common

namespace MathlibExt.Geometry.SpherePacking.MagicFunction.b.Schwartz.J1Smooth

noncomputable section

open scoped Interval Manifold Topology UpperHalfPlane MatrixGroups ModularForm
open Complex Real Set MeasureTheory Filter intervalIntegral UpperHalfPlane
open MathlibExt.Geometry.SpherePacking.MagicFunction.Parametrisations
  MathlibExt.Geometry.SpherePacking.MagicFunction.b.RealIntegrals
  MathlibExt.Geometry.SpherePacking.MagicFunction.b.PsiBounds
open Matrix ModularGroup ModularForm MathlibExt.Geometry.SpherePacking.Integration
  MathlibExt.Geometry.SpherePacking.Integration.DifferentiationUnderIntegral
  MathlibExt.RadialSchwartz

/-- For $t \in (0, 1]$, $\psi_T'(-1 + it) = \psi_S(i/t)\,(it)^2$, where $-1 + it = z_1'(t)$ and
$\psi_T'$ is the extension of $\psi_T$ to $\mathbb{C}$ by $0$ off $\mathbb{H}$. -/
public lemma ψT'_z₁'_eq (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) :
    ψT' (z₁' t) = ψS.resToImagAxis (1 / t) * ((Complex.I : ℂ) * (t : ℂ)) ^ (2 : ℕ) := by
  have ht0 : 0 < t := ht.1; have hz_im : 0 < (z₁' t).im := im_z₁'_pos (t := t) ht
  let z : ℍ := ⟨z₁' t, hz_im⟩
  have hψT : ψT z = ψS ((S * T) • z) * (z + 1 : ℂ) ^ (2 : ℕ) := by
    simpa using ((by simpa using congrArg (fun f : ℍ → ℂ => f z) ψS_slash_ST :
      (ψS ∣[(-2 : ℤ)] (S * T)) z = ψT z).symm.trans (by simpa using slashST' (z := z) (F := ψS)))
  have hzplus : (z + 1 : ℂ) = (Complex.I : ℂ) * (t : ℂ) := by
    simpa [mul_assoc, mul_left_comm, mul_comm, add_left_comm, add_comm] using
      congrArg (fun w : ℂ => w + (1 : ℂ)) (z₁'_eq_of_mem (t := t) (mem_Icc_of_Ioc ht))
  have hsmul : (S * T) • z = (⟨(Complex.I : ℂ) * (1 / t), by simp [ht0]⟩ : ℍ) := by
    ext1
    rw [coe_ST_smul (z := z), show ((z : ℂ) + 1) = (Complex.I : ℂ) * (t : ℂ) from hzplus]
    field_simp [show (t : ℂ) ≠ 0 by exact_mod_cast ne_of_gt ht0, Complex.I_ne_zero]; simp
  have hψS' : ψS ((S * T) • z) = ψS.resToImagAxis (1 / t) := by
    rw [hsmul]; simp [Function.resToImagAxis, ht0]
  have heq : ψT' (z₁' t) = ψT z := by simp [ψT', hz_im, z]
  rw [hψS', hzplus] at hψT
  simpa [heq] using hψT

private lemma continuousOn_ψT'_z₁' : ContinuousOn (fun t : ℝ => ψT' (z₁' t)) (Ioo (0 : ℝ) 1) :=
  MagicFunction.continuousOn_ψT'_z₁'_of (k := 2) (ψS := ψS) (ψT' := ψT')
    (Function.continuousOn_resToImagAxis_Ici_one_of (F := ψS) continuous_ψS) ψT'_z₁'_eq

private lemma exists_bound_norm_ψT'_z₁' : ∃ M, ∀ t ∈ Ioo (0 : ℝ) 1, ‖ψT' (z₁' t)‖ ≤ M :=
  MagicFunction.exists_bound_norm_ψT'_z₁'_of (k := 2) (ψS := ψS) (ψT' := ψT')
    exists_bound_norm_ψS_resToImagAxis_Ici_one ψT'_z₁'_eq

private lemma hfEq_J₁' : J₁' = fun x : ℝ ↦ (1 : ℂ) * SmoothJ15Common.I ψT' z₁' 0 x := by
  funext x
  simp [SmoothJ15Common.I, SmoothJ15Common.gN, SmoothJ15Common.hf, SmoothJ15Common.coeff,
    μIoo01, RealIntegrals.J₁',
    DifferentiationUnderIntegral.g, DifferentiationUnderIntegral.gN,
    mul_assoc, mul_left_comm, mul_comm,
    intervalIntegral_eq_integral_uIoc, zero_le_one, uIoc_of_le, integral_Ioc_eq_integral_Ioo]

/-- The integral $J_1'$ is $C^\infty$ on $\mathbb{R}$. -/
@[fun_prop] public theorem contDiff_J₁' : ContDiff ℝ (⊤ : ℕ∞) J₁' :=
  SmoothJ15Common.contDiff_of_eq_I0_smul (ψ := ψT') (z := z₁') (c := (1 : ℂ))
    continuousOn_ψT'_z₁' continuous_z₁' exists_bound_norm_ψT'_z₁' norm_z₁'_le_two hfEq_J₁'

/-- Schwartz-type decay of the integral $J_1'$ on $[0, \infty)$: for all $k, n \in \mathbb{N}$ there
is $C$ with $x^k\,\lVert D^n J_1'(x)\rVert \le C$ for all real $x \ge 0$, where $D^n$ is the $n$-th
iterated Fréchet derivative. -/
public theorem decay_J₁' :
    ∀ (k n : ℕ), ∃ C, ∀ x : ℝ, 0 ≤ x → ‖x‖ ^ k * ‖iteratedFDeriv ℝ n J₁' x‖ ≤ C :=
  SmoothJ15Common.decay_of_eq_I0_smul (ψ := ψT') (z := z₁') (c := (1 : ℂ))
    continuousOn_ψT'_z₁' continuous_z₁' exists_bound_norm_ψT'_z₁' norm_z₁'_le_two
    (fun t ht => by simp [z₁'_eq_of_mem (t := t) (mem_Icc_of_Ioo ht)])
    ψT'_z₁'_eq hfEq_J₁'

end

end MathlibExt.Geometry.SpherePacking.MagicFunction.b.Schwartz.J1Smooth

/-! # Smooth J5: smoothness and decay bounds for `RealIntegrals.J₅'` via differentiation under
the integral sign. -/

namespace MathlibExt.Geometry.SpherePacking.MagicFunction.b.Schwartz.J5Smooth

noncomputable section

open scoped Interval Manifold Topology UpperHalfPlane MatrixGroups ModularForm
open Complex Real Set MeasureTheory Filter intervalIntegral UpperHalfPlane
  MathlibExt.RadialSchwartz
open MathlibExt.Geometry.SpherePacking.MagicFunction.Parametrisations
  MathlibExt.Geometry.SpherePacking.MagicFunction.b.RealIntegrals
  MathlibExt.Geometry.SpherePacking.MagicFunction.b.PsiBounds
  MathlibExt.Geometry.SpherePacking.MagicFunction.b.PsiBounds.PsiExpBounds
  MathlibExt.Geometry.SpherePacking.Integration
  MathlibExt.Geometry.SpherePacking.Integration.DifferentiationUnderIntegral Matrix ModularGroup
  ModularForm MathlibExt.Geometry.SpherePacking.MagicFunction
  MathlibExt.Geometry.SpherePacking.MagicFunction.b.Schwartz

lemma continuousOn_ψI'_z₅' : ContinuousOn (fun t : ℝ => ψI' (z₅' t)) (Ioo (0 : ℝ) 1) := by
  refine continuousOn_iff_continuous_domRestrict.2 ?_
  have him : ∀ t : Ioo (0 : ℝ) 1, 0 < (z₅' (t : ℝ)).im := fun t =>
    im_z₅'_pos (t := (t : ℝ)) ⟨t.2.1, t.2.2.le⟩
  exact continuous_comp_upperHalfPlane_mk (ψT := ψI) (ψT' := ψI')
    MagicFunction.b.PsiBounds.continuous_ψI (z := fun t : Ioo (0 : ℝ) 1 => z₅' (t : ℝ))
    (continuous_z₅'.comp continuous_subtype_val) him (fun t => by simp [ψI', him t])

/-- For $t \in (0, 1]$, $\psi_I'(it) = \psi_S(i/t)\,(it)^2$, where $it = z_5'(t)$ and $\psi_I'$ is
the extension of $\psi_I$ to $\mathbb{C}$ by $0$ off $\mathbb{H}$. -/
public lemma ψI'_z₅'_eq (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) :
    ψI' (z₅' t) = ψS.resToImagAxis (1 / t) * ((Complex.I : ℂ) * (t : ℂ)) ^ (2 : ℕ) := by
  have ht0 : 0 < t := ht.1
  have hz5 : z₅' t = (Complex.I : ℂ) * (t : ℂ) := by
    simpa [mul_assoc, mul_left_comm, mul_comm] using z₅'_eq_of_mem (t := t) (mem_Icc_of_Ioc ht)
  have hz_im : 0 < (z₅' t).im := by simpa [hz5] using ht0
  let z : ℍ := ⟨z₅' t, hz_im⟩
  have htne : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
  have hsmul : S • z = (⟨(Complex.I : ℂ) * (1 / t), by simp [ht0]⟩ : ℍ) := by
    ext1
    calc (↑(S • z) : ℂ) = (-1 : ℂ) / (z : ℂ) := by simpa using coe_S_smul z
      _ = (-1 : ℂ) / ((Complex.I : ℂ) * (t : ℂ)) := by simp [z, hz5]
      _ = (Complex.I : ℂ) * (1 / t) := by field_simp [htne, Complex.I_ne_zero]; simp
  have hψS' :
      ψS (SpecialLinearGroup.toGL ((SpecialLinearGroup.map (Int.castRingHom ℝ)) S) • z) =
        ψS.resToImagAxis (1 / t) := by
    simp [Function.resToImagAxis, ht0,
      show SpecialLinearGroup.toGL ((SpecialLinearGroup.map (Int.castRingHom ℝ)) S) • z =
        (⟨(Complex.I : ℂ) * (1 / t), by simp [ht0]⟩ : ℍ) by simpa using hsmul]
  have hzcoe : (z : ℂ) = (Complex.I : ℂ) * (t : ℂ) := by simp [z, hz5]
  simpa [show ψI' (z₅' t) = ψI z from by simp [ψI', hz_im, z], hψS', hzcoe] using
    ((congrArg (fun f : ℍ → ℂ => f z) ψS_slash_S).symm.trans
      (by simpa using slashS' (z := z) (F := ψS)) :
      ψI z = ψS (S • z) * (z : ℂ) ^ (2 : ℕ))

lemma exists_bound_norm_ψI'_z₅' :
    ∃ M, ∀ t ∈ Ioo (0 : ℝ) 1, ‖ψI' (z₅' t)‖ ≤ M := by
  obtain ⟨M, hM⟩ := exists_bound_norm_ψS_resToImagAxis_Ici_one
  refine ⟨M, fun t ht => ?_⟩
  have ht0 : 0 < t := ht.1; have htle : t ≤ 1 := ht.2.le
  have hψS : ‖ψS.resToImagAxis (1 / t)‖ ≤ M :=
    hM (1 / t) (by simpa using one_div_le_one_div_of_le ht0 htle)
  calc ‖ψI' (z₅' t)‖ ≤ M * t ^ 2 := by
        have hEq := ψI'_z₅'_eq (t := t) ⟨ht.1, htle⟩; simp_all
    _ ≤ M := by
      simpa using mul_le_mul_of_nonneg_left (pow_le_one₀ ht0.le htle)
        ((norm_nonneg _).trans hψS)

private lemma hfEq_J₅' : J₅' = fun x : ℝ ↦ (-2 : ℂ) * SmoothJ15Common.I ψI' z₅' 0 x := by
  funext x
  simp [SmoothJ15Common.I, SmoothJ15Common.gN, SmoothJ15Common.hf, SmoothJ15Common.coeff,
    μIoo01, RealIntegrals.J₅',
    DifferentiationUnderIntegral.gN, DifferentiationUnderIntegral.g,
    intervalIntegral_eq_integral_uIoc, zero_le_one, uIoc_of_le, integral_Ioc_eq_integral_Ioo,
    mul_assoc, mul_left_comm, mul_comm]

/-- The integral $J_5'$ is $C^\infty$ on $\mathbb{R}$. -/
@[fun_prop] public theorem contDiff_J₅' : ContDiff ℝ (⊤ : ℕ∞) J₅' :=
  SmoothJ15Common.contDiff_of_eq_I0_smul (ψ := ψI') (z := z₅') (c := (-2 : ℂ))
    continuousOn_ψI'_z₅' continuous_z₅' exists_bound_norm_ψI'_z₅'
    (fun t => (norm_z₅'_le_one t).trans (by norm_num)) hfEq_J₅'

/-- Schwartz-type decay of the integral $J_5'$ on $[0, \infty)$: for all $k, n \in \mathbb{N}$ there
is $C$ with $x^k\,\lVert D^n J_5'(x)\rVert \le C$ for all real $x \ge 0$, where $D^n$ is the $n$-th
iterated Fréchet derivative. -/
public theorem decay_J₅' :
    ∀ (k n : ℕ), ∃ C, ∀ x : ℝ, 0 ≤ x → ‖x‖ ^ k * ‖iteratedFDeriv ℝ n J₅' x‖ ≤ C :=
  SmoothJ15Common.decay_of_eq_I0_smul (ψ := ψI') (z := z₅') (c := (-2 : ℂ))
    continuousOn_ψI'_z₅' continuous_z₅' exists_bound_norm_ψI'_z₅'
    (fun t => (norm_z₅'_le_one t).trans (by norm_num))
    (fun t ht => by simp [z₅'_eq_of_mem (t := t) (mem_Icc_of_Ioo ht)])
    ψI'_z₅'_eq hfEq_J₅'

end

end MathlibExt.Geometry.SpherePacking.MagicFunction.b.Schwartz.J5Smooth

noncomputable section


namespace MathlibExt.Geometry.SpherePacking.Integration.SmoothIntegralCommon

open scoped Interval
open Complex Real Set MeasureTheory Filter intervalIntegral
open MathlibExt.Geometry.SpherePacking.Integration.DifferentiationUnderIntegral

variable {coeff hf : ℝ → ℂ}

/-- For functions $c, h : \mathbb{R} \to \mathbb{C}$ (the implicit arguments `coeff` and `hf`),
$n \in \mathbb{N}$ and real $x$, the interval integral $\int_0^1 c(t)^n\, h(t)\, e^{x\,c(t)}\,dt$
(which is $0$ when the integrand is not integrable). -/
@[expose] public def I (n : ℕ) (x : ℝ) : ℂ :=
  ∫ t in (0 : ℝ)..1, gN (coeff := coeff) (hf := hf) n x t

/-- If $c, h : \mathbb{R} \to \mathbb{C}$ are continuous, $\lvert h(t)\rvert \le M$ for some $M$ and
all $t \in (0, 1]$, and $\lvert c(t)\rvert \le 2\pi$ for all real $t$, then
$x \mapsto \int_0^1 h(t)\, e^{x\,c(t)}\,dt$ is $C^\infty$ on $\mathbb{R}$. -/
public theorem contDiff_integral
    (continuous_hf : Continuous hf)
    (continuous_coeff : Continuous coeff)
    (exists_bound_norm_h : ∃ M, ∀ t ∈ (Ι (0 : ℝ) 1), ‖hf t‖ ≤ M)
    (coeff_norm_le : ∀ t : ℝ, ‖coeff t‖ ≤ 2 * Real.pi) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ ↦ I (coeff := coeff) (hf := hf) 0 x) := by
  simpa using
    MathlibExt.RadialSchwartz.contDiff_of_hasDerivAt_succ (I := I (coeff := coeff) (hf := hf))
      (fun n x => by
        exact hasDerivAt_integral_gN_of_continuous (coeff := coeff) (hf := hf)
          continuous_hf continuous_coeff exists_bound_norm_h coeff_norm_le n x)

/-- The `n`-th iterated derivative of `x ↦ I 0 x` equals `x ↦ I n x`. -/
private lemma iteratedDeriv_I_eq
    (continuous_hf : Continuous hf) (continuous_coeff : Continuous coeff)
    (exists_bound_norm_h : ∃ M, ∀ t ∈ (Ι (0 : ℝ) 1), ‖hf t‖ ≤ M)
    (coeff_norm_le : ∀ t : ℝ, ‖coeff t‖ ≤ 2 * Real.pi) (n : ℕ) :
    iteratedDeriv n (fun x : ℝ ↦ I (coeff := coeff) (hf := hf) 0 x) =
      fun x : ℝ ↦ I (coeff := coeff) (hf := hf) n x := by
  simpa using MathlibExt.RadialSchwartz.iteratedDeriv_eq_of_hasDerivAt_succ
    (I := fun (n : ℕ) (x : ℝ) => I (coeff := coeff) (hf := hf) n x)
    (fun n x => by
      simpa [I] using hasDerivAt_integral_gN_of_continuous (coeff := coeff) (hf := hf)
        continuous_hf continuous_coeff exists_bound_norm_h coeff_norm_le (n := n) (x₀ := x)) n

/-- Pointwise bound on `‖I n x‖` when `Re (coeff t) = -π` and `coeff`, `hf` are bounded. -/
private lemma norm_I_le_of_coeff_re
    (coeff_norm_le : ∀ t : ℝ, ‖coeff t‖ ≤ 2 * Real.pi)
    (coeff_re : ∀ t : ℝ, (coeff t).re = (-Real.pi : ℝ))
    {Mh : ℝ} (hMh : ∀ t ∈ (Ι (0 : ℝ) 1), ‖hf t‖ ≤ Mh) (n : ℕ) (x : ℝ) :
    ‖I (coeff := coeff) (hf := hf) n x‖ ≤
      (2 * Real.pi) ^ n * Mh * Real.exp (-Real.pi * x) := by
  rw [I]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := (1 : ℝ))
    (C := (2 * Real.pi) ^ n * Mh * Real.exp (-Real.pi * x))
    (f := fun t : ℝ ↦ gN (coeff := coeff) (hf := hf) n x t) (fun t ht => ?_)).trans_eq (by simp)
  have hmul : ‖coeff t‖ ^ n * ‖hf t‖ ≤ (2 * Real.pi) ^ n * Mh :=
    mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (coeff_norm_le t) n) (hMh t ht)
      (norm_nonneg _) (pow_nonneg (by positivity : 0 ≤ 2 * Real.pi) _)
  calc ‖gN (coeff := coeff) (hf := hf) n x t‖
      = ‖coeff t‖ ^ n * ‖hf t‖ * ‖cexp ((x : ℂ) * coeff t)‖ := by
        simp [gN, g, norm_pow, mul_left_comm, mul_comm, mul_assoc]
    _ ≤ (2 * Real.pi) ^ n * Mh * Real.exp (-Real.pi * x) := by
        simpa [mul_assoc, Complex.norm_exp, Complex.mul_re, coeff_re t, mul_comm] using
          mul_le_mul_of_nonneg_right hmul (norm_nonneg (cexp ((x : ℂ) * coeff t)))

/-- Let $c, h : \mathbb{R} \to \mathbb{C}$ be continuous, with $\lvert h(t)\rvert \le M$ for some
$M$ and all $t \in (0, 1]$, $\lvert c(t)\rvert \le 2\pi$ and $\operatorname{Re} c(t) = -\pi$ for all
real $t$. Then $f(x) = \int_0^1 h(t)\, e^{x\,c(t)}\,dt$ satisfies: for all $k, n \in \mathbb{N}$
there is $C$ with $x^k\,\lVert D^n f(x)\rVert \le C$ for all real $x \ge 0$, where $D^n$ is the
$n$-th iterated Fréchet derivative. -/
public theorem decay_integral_of_coeff_re (continuous_hf : Continuous hf)
    (continuous_coeff : Continuous coeff)
    (exists_bound_norm_h : ∃ M, ∀ t ∈ (Ι (0 : ℝ) 1), ‖hf t‖ ≤ M)
    (coeff_norm_le : ∀ t : ℝ, ‖coeff t‖ ≤ 2 * Real.pi)
    (coeff_re : ∀ t : ℝ, (coeff t).re = (-Real.pi : ℝ)) :
    ∀ (k n : ℕ), ∃ C, ∀ x : ℝ, 0 ≤ x →
      ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (fun x : ℝ ↦ I (coeff := coeff) (hf := hf) 0 x) x‖ ≤ C :=
    fun k n => by
  obtain ⟨B, hB⟩ := MathlibExt.RadialSchwartz.exists_bound_pow_mul_exp_neg_mul
    (k := k) (b := Real.pi) Real.pi_pos
  obtain ⟨Mh, hMh⟩ := exists_bound_norm_h
  have hMh0 : 0 ≤ Mh := (norm_nonneg (hf 1)).trans (hMh 1 (by simp))
  have hrepr := iteratedDeriv_I_eq continuous_hf continuous_coeff ⟨Mh, hMh⟩ coeff_norm_le n
  refine ⟨(2 * Real.pi) ^ n * Mh * B, fun x hx => ?_⟩
  calc ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (fun x : ℝ ↦ I (coeff := coeff) (hf := hf) 0 x) x‖
      = x ^ k * ‖I (coeff := coeff) (hf := hf) n x‖ := by
        simp [Real.norm_eq_abs, abs_of_nonneg hx, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
          congrFun hrepr x]
    _ ≤ x ^ k * ((2 * Real.pi) ^ n * Mh * Real.exp (-Real.pi * x)) := by
        gcongr; exact norm_I_le_of_coeff_re coeff_norm_le coeff_re hMh n x
    _ = (2 * Real.pi) ^ n * Mh * (x ^ k * Real.exp (-Real.pi * x)) := by ring
    _ ≤ (2 * Real.pi) ^ n * Mh * B := mul_le_mul_of_nonneg_left (hB x hx)
          (mul_nonneg (pow_nonneg (by positivity) n) hMh0)

end MathlibExt.Geometry.SpherePacking.Integration.SmoothIntegralCommon

namespace MathlibExt.Geometry.SpherePacking.MagicFunction.b.Schwartz.SmoothJ24Common

open scoped Interval UpperHalfPlane

open Complex Real Set MeasureTheory Filter intervalIntegral
open MathlibExt.Geometry.SpherePacking.MagicFunction.b.PsiBounds
    MathlibExt.RadialSchwartz

/-- For $z : \mathbb{R} \to \mathbb{C}$, the function $t \mapsto \pi i\, z(t)$, the coefficient of
$x$ in the exponent of the $J_2'$ and $J_4'$ integrands. -/
@[expose] public def coeff (z : ℝ → ℂ) : ℝ → ℂ := fun t : ℝ ↦ ((π : ℂ) * I) * z t

private lemma continuous_ψT'_comp {z : ℝ → ℂ} (hz : Continuous z) (him : ∀ t : ℝ, 0 < (z t).im) :
    Continuous fun t : ℝ => ψT' (z t) := by
  refine MathlibExt.Geometry.SpherePacking.Integration.continuous_comp_upperHalfPlane_mk
    (ψT := ψT) (ψT' := ψT') (MagicFunction.b.PsiBounds.continuous_ψT)
    (z := z) hz him (fun t => by simp [ψT', him t])

/-- If $\lvert z(t)\rvert \le 2$ for all real $t$, then $\lvert \pi i\, z(t)\rvert \le 2\pi$ for all
real $t$. -/
public lemma coeff_norm_le {z : ℝ → ℂ} (hnorm : ∀ t : ℝ, ‖z t‖ ≤ 2) (t : ℝ) :
    ‖coeff z t‖ ≤ 2 * π := by
  simpa [coeff, mul_assoc, abs_of_nonneg Real.pi_pos.le, mul_comm] using
    mul_le_mul_of_nonneg_left (hnorm t) Real.pi_pos.le

private lemma exists_bound_norm_hf_mul {z : ℝ → ℂ} (c : ℂ) (hz : Continuous z)
    (him : ∀ t : ℝ, 0 < (z t).im) :
    ∃ M, ∀ t ∈ (Ι (0 : ℝ) 1), ‖c * ψT' (z t)‖ ≤ M := by
  simpa using Integration.exists_bound_norm_uIoc_zero_one_of_continuous
    (f := fun t : ℝ => c * ψT' (z t)) (continuous_const.mul (continuous_ψT'_comp (z := z) hz him))

/-- Let $z : \mathbb{R} \to \mathbb{C}$ be continuous with $\operatorname{Im} z(t) > 0$ and
$\lvert z(t)\rvert \le 2$ for all real $t$, and $c \in \mathbb{C}$. If
$f(x) = \int_0^1 c\,\psi_T'(z(t))\, e^{\pi i x z(t)}\,dt$ for all real $x$, then
$f : \mathbb{R} \to \mathbb{C}$ is $C^\infty$. -/
public theorem contDiff_of_eq_I0_mul {z : ℝ → ℂ} {c : ℂ} {f : ℝ → ℂ}
    (hfEq :
      ∀ x : ℝ,
        f x =
          MathlibExt.Geometry.SpherePacking.Integration.SmoothIntegralCommon.I
            (coeff := coeff z) (hf := fun t : ℝ ↦ c * ψT' (z t)) 0 x)
    (hz : Continuous z) (him : ∀ t : ℝ, 0 < (z t).im) (hnorm : ∀ t : ℝ, ‖z t‖ ≤ 2) :
    ContDiff ℝ (⊤ : ℕ∞) f := by
  simpa [funext hfEq] using
    (MathlibExt.Geometry.SpherePacking.Integration.SmoothIntegralCommon.contDiff_integral
      (coeff := coeff z) (hf := fun t : ℝ ↦ c * ψT' (z t))
      (continuous_const.mul (continuous_ψT'_comp (z := z) hz him))
      (continuous_const.mul hz)
      (exists_bound_norm_hf_mul (z := z) (c := c) hz him) (coeff_norm_le (z := z) hnorm))

/-- Let $z : \mathbb{R} \to \mathbb{C}$ be continuous with $\operatorname{Im} z(t) > 0$,
$\lvert z(t)\rvert \le 2$ and $\operatorname{Im} z(t) = 1$ for all real $t$, and $c \in \mathbb{C}$.
If $f(x) = \int_0^1 c\,\psi_T'(z(t))\, e^{\pi i x z(t)}\,dt$ for all real $x$, then for all
$k, n \in \mathbb{N}$ there is $C$ with $x^k\,\lVert D^n f(x)\rVert \le C$ for all real $x \ge 0$,
where $D^n$ is the $n$-th iterated Fréchet derivative. -/
public theorem decay_of_eq_I0_of_coeff_re_mul {z : ℝ → ℂ} {c : ℂ} {f : ℝ → ℂ}
    (hfEq :
      ∀ x : ℝ,
        f x =
          MathlibExt.Geometry.SpherePacking.Integration.SmoothIntegralCommon.I
            (coeff := coeff z) (hf := fun t : ℝ ↦ c * ψT' (z t)) 0 x)
    (hz : Continuous z) (him : ∀ t : ℝ, 0 < (z t).im) (hnorm : ∀ t : ℝ, ‖z t‖ ≤ 2)
    (him1 : ∀ t : ℝ, (z t).im = 1) :
    ∀ (k n : ℕ), ∃ C, ∀ x : ℝ, 0 ≤ x → ‖x‖ ^ k * ‖iteratedFDeriv ℝ n f x‖ ≤ C := by
  simpa [funext hfEq] using
    (MathlibExt.Geometry.SpherePacking.Integration.SmoothIntegralCommon.decay_integral_of_coeff_re
      (coeff := coeff z) (hf := fun t : ℝ ↦ c * ψT' (z t))
      (continuous_const.mul (continuous_ψT'_comp (z := z) hz him))
      (continuous_const.mul hz)
      (exists_bound_norm_hf_mul (z := z) (c := c) hz him) (coeff_norm_le (z := z) hnorm)
      (coeff_re := fun t => by
        simp [coeff, Complex.mul_re, him1 t, mul_assoc]))

end MathlibExt.Geometry.SpherePacking.MagicFunction.b.Schwartz.SmoothJ24Common

namespace MathlibExt.Geometry.SpherePacking.MagicFunction.b.Schwartz.J2Smooth

open scoped Interval Manifold Topology UpperHalfPlane
open Complex Real Set MeasureTheory Filter intervalIntegral
  MathlibExt.Geometry.SpherePacking.MagicFunction.Parametrisations
  MagicFunction.b.RealIntegrals MagicFunction.b.PsiBounds
      MathlibExt.RadialSchwartz

private lemma hfEq_J₂' (x : ℝ) :
    J₂' x = MathlibExt.Geometry.SpherePacking.Integration.SmoothIntegralCommon.I
      (coeff := SmoothJ24Common.coeff z₂')
      (hf := fun t : ℝ ↦ (1 : ℂ) * ψT' (z₂' t)) 0 x := by
  simp [Integration.SmoothIntegralCommon.I, RealIntegrals.J₂', SmoothJ24Common.coeff,
    MathlibExt.Geometry.SpherePacking.Integration.DifferentiationUnderIntegral.gN,
    Integration.DifferentiationUnderIntegral.g, mul_assoc, mul_left_comm, mul_comm]

/-- The integral $J_2'$ is $C^\infty$ on $\mathbb{R}$. -/
@[fun_prop] public theorem contDiff_J₂' : ContDiff ℝ (⊤ : ℕ∞) J₂' :=
  SmoothJ24Common.contDiff_of_eq_I0_mul (z := z₂') (c := (1 : ℂ)) hfEq_J₂'
    continuous_z₂' (fun t => by simp) norm_z₂'_le_two

/-- Schwartz-type decay of the integral $J_2'$ on $[0, \infty)$: for all $k, n \in \mathbb{N}$ there
is $C$ with $x^k\,\lVert D^n J_2'(x)\rVert \le C$ for all real $x \ge 0$, where $D^n$ is the $n$-th
iterated Fréchet derivative. -/
public theorem decay_J₂' :
    ∀ (k n : ℕ), ∃ C, ∀ x : ℝ, 0 ≤ x → ‖x‖ ^ k * ‖iteratedFDeriv ℝ n J₂' x‖ ≤ C :=
  SmoothJ24Common.decay_of_eq_I0_of_coeff_re_mul (z := z₂') (c := (1 : ℂ)) hfEq_J₂'
    continuous_z₂' (fun t => by simp) norm_z₂'_le_two im_z₂'_eq_one

end MathlibExt.Geometry.SpherePacking.MagicFunction.b.Schwartz.J2Smooth

namespace MathlibExt.Geometry.SpherePacking.MagicFunction.b.Schwartz.J4Smooth

open scoped Interval Manifold Topology UpperHalfPlane
open Complex Real Set MeasureTheory Filter intervalIntegral
  MathlibExt.Geometry.SpherePacking.MagicFunction.Parametrisations
  MagicFunction.b.RealIntegrals MagicFunction.b.PsiBounds
      MathlibExt.RadialSchwartz

private lemma hfEq_J₄' (x : ℝ) :
    J₄' x = MathlibExt.Geometry.SpherePacking.Integration.SmoothIntegralCommon.I
      (coeff := SmoothJ24Common.coeff z₄')
      (hf := fun t : ℝ ↦ (-1 : ℂ) * ψT' (z₄' t)) 0 x := by
  simp [Integration.SmoothIntegralCommon.I, RealIntegrals.J₄', SmoothJ24Common.coeff,
    MathlibExt.Geometry.SpherePacking.Integration.DifferentiationUnderIntegral.gN,
    Integration.DifferentiationUnderIntegral.g, mul_assoc, mul_left_comm, mul_comm]

/-- The integral $J_4'$ is $C^\infty$ on $\mathbb{R}$. -/
@[fun_prop] public theorem contDiff_J₄' : ContDiff ℝ (⊤ : ℕ∞) J₄' :=
  SmoothJ24Common.contDiff_of_eq_I0_mul (z := z₄') (c := (-1 : ℂ)) hfEq_J₄'
    continuous_z₄' (fun t => by simp) norm_z₄'_le_two

/-- Schwartz-type decay of the integral $J_4'$ on $[0, \infty)$: for all $k, n \in \mathbb{N}$ there
is $C$ with $x^k\,\lVert D^n J_4'(x)\rVert \le C$ for all real $x \ge 0$, where $D^n$ is the $n$-th
iterated Fréchet derivative. -/
public theorem decay_J₄' :
    ∀ (k n : ℕ), ∃ C, ∀ x : ℝ, 0 ≤ x → ‖x‖ ^ k * ‖iteratedFDeriv ℝ n J₄' x‖ ≤ C :=
  SmoothJ24Common.decay_of_eq_I0_of_coeff_re_mul (z := z₄') (c := (-1 : ℂ)) hfEq_J₄'
    continuous_z₄' (fun t => by simp) norm_z₄'_le_two im_z₄'_eq_one

end MathlibExt.Geometry.SpherePacking.MagicFunction.b.Schwartz.J4Smooth

namespace MathlibExt.Geometry.SpherePacking.MagicFunction.b.Schwartz.J3Smooth

open scoped Interval Manifold Topology UpperHalfPlane MatrixGroups ModularForm
open Complex Real Set intervalIntegral
open MathlibExt.Geometry.SpherePacking.MagicFunction.Parametrisations
  MathlibExt.Geometry.SpherePacking.MagicFunction.b.RealIntegrals
      MathlibExt.RadialSchwartz
open Matrix ModularGroup ModularForm

/-- For $t \in [0, 1]$, $\psi_T'(1 + it) = \psi_I'(it)$, that is,
$\psi_T'(z_3'(t)) = \psi_I'(z_5'(t))$, where $\psi_T'$ and $\psi_I'$ are the extensions of $\psi_T$
and $\psi_I$ to $\mathbb{C}$ by $0$ off $\mathbb{H}$ (at $t = 0$ both sides are $0$). -/
public lemma ψT'_z₃'_eq_ψI'_z₅' (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    ψT' (z₃' t) = ψI' (z₅' t) := by
  simpa using MagicFunction.b.PsiParamRelations.ψT'_z₃'_eq_ψI'_z₅' (t := t) ht

lemma J₃'_eq (x : ℝ) :
    J₃' x = (-1 / 2 : ℂ) * cexp ((π : ℂ) * Complex.I * (x : ℂ)) * J₅' x := by
  have hJ3 :
      J₃' x =
        (∫ t in (0 : ℝ)..1,
            (Complex.I : ℂ) * ψI' (z₅' t) * cexp (π * (Complex.I : ℂ) * x * (z₅' t))) *
          cexp (π * (Complex.I : ℂ) * x) := by
    calc
      J₃' x
          = ∫ t in (0 : ℝ)..1,
              (Complex.I : ℂ) * ψT' (z₃' t) * cexp (π * (Complex.I : ℂ) * x * (z₃' t)) := by
              simp [RealIntegrals.J₃']
      _ = ∫ t in (0 : ℝ)..1,
              (Complex.I : ℂ) * ψI' (z₅' t) * cexp (π * (Complex.I : ℂ) * x * (z₅' t)) *
                cexp (π * (Complex.I : ℂ) * x) := by
              refine intervalIntegral.integral_congr fun t ht => ?_
              have htIcc : t ∈ Icc (0 : ℝ) 1 := by
                simpa [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using ht
              have hψ := ψT'_z₃'_eq_ψI'_z₅' (t := t) htIcc
              have hcexp : cexp (π * (Complex.I : ℂ) * x * (z₃' t)) =
                  cexp (π * (Complex.I : ℂ) * x * (z₅' t)) *
                    cexp (π * (Complex.I : ℂ) * x) := by
                have hz : z₃' t = z₅' t + 1 := by
                  simp [z₃'_eq_of_mem htIcc, z₅'_eq_of_mem htIcc, add_comm]
                simp [hz, mul_add, mul_assoc, mul_left_comm, mul_comm, Complex.exp_add]
              grind only
      _ = (∫ t in (0 : ℝ)..1,
              (Complex.I : ℂ) * ψI' (z₅' t) * cexp (π * (Complex.I : ℂ) * x * (z₅' t))) *
            cexp (π * (Complex.I : ℂ) * x) := integral_mul_const _ _
  have hK :
      (∫ t in (0 : ℝ)..1,
          (Complex.I : ℂ) * ψI' (z₅' t) * cexp (π * (Complex.I : ℂ) * x * (z₅' t))) =
        (-1 / 2 : ℂ) * J₅' x := by
    set K : ℂ :=
      ∫ t in (0 : ℝ)..1, (Complex.I : ℂ) * ψI' (z₅' t) * cexp (π * (Complex.I : ℂ) * x * (z₅' t))
    have hJ5 : J₅' x = (-2 : ℂ) * K := by simp [RealIntegrals.J₅', K]
    grind only
  calc
    J₃' x = ((-1 / 2 : ℂ) * J₅' x) * cexp (π * (Complex.I : ℂ) * x) := by simpa [hK] using hJ3
    _ = (-1 / 2 : ℂ) * cexp ((π : ℂ) * Complex.I * (x : ℂ)) * J₅' x := by ring_nf

/-- The integral $J_3'$ is $C^\infty$ on $\mathbb{R}$. -/
@[fun_prop] public theorem contDiff_J₃' : ContDiff ℝ (⊤ : ℕ∞) J₃' := by
  have hExp : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ ↦ cexp ((π : ℂ) * Complex.I * (x : ℂ))) :=
    ((contDiff_const.mul contDiff_const).mul ofRealCLM.contDiff).cexp
  have hmul : ContDiff ℝ (⊤ : ℕ∞)
      (fun x : ℝ ↦ (-1 / 2 : ℂ) * cexp ((π : ℂ) * Complex.I * (x : ℂ)) * J₅' x) :=
    (contDiff_const.mul hExp).mul MagicFunction.b.Schwartz.J5Smooth.contDiff_J₅'
  have hEq : (fun x : ℝ ↦ (-1 / 2 : ℂ) * cexp ((π : ℂ) * Complex.I * (x : ℂ)) * J₅' x) = J₃' :=
    funext fun x => by
      simpa [mul_assoc, mul_left_comm, mul_comm] using (J₃'_eq (x := x)).symm
  simpa [hEq] using hmul

/-- Schwartz-type decay of the integral $J_3'$ on $[0, \infty)$: for all $k, n \in \mathbb{N}$ there
is $C$ with $x^k\,\lVert D^n J_3'(x)\rVert \le C$ for all real $x \ge 0$, where $D^n$ is the $n$-th
iterated Fréchet derivative. -/
public theorem decay_J₃' :
    ∀ (k n : ℕ), ∃ C, ∀ x : ℝ, 0 ≤ x → ‖x‖ ^ k * ‖iteratedFDeriv ℝ n J₃' x‖ ≤ C := fun k n => by
  let f : ℝ → ℂ := fun x ↦ (-1 / 2 : ℂ) • cexp ((x : ℂ) * ((Real.pi : ℂ) * Complex.I))
  have hf_cont : ContDiff ℝ (⊤ : ℕ∞) f := by
    simpa [f] using ((ofRealCLM.contDiff.mul contDiff_const).cexp.const_smul (-1 / 2 : ℂ))
  obtain ⟨C, hC⟩ := decay_iteratedFDeriv_mul_of_bound_left
    (f := f) (g := J₅') (k := k) (n := n) (B := fun m ↦ (1 / 2 : ℝ) * Real.pi ^ m)
    hf_cont MagicFunction.b.Schwartz.J5Smooth.contDiff_J₅'
    norm_iteratedFDeriv_smul_cexp_mul_pi_I_le
    (fun m => by simpa using (MagicFunction.b.Schwartz.J5Smooth.decay_J₅' (k := k) (n := m)))
  refine ⟨C, fun x hx => ?_⟩
  have hJ3fun : J₃' = fun y : ℝ ↦ f y * J₅' y :=
    funext fun y => by simp [f, mul_assoc, mul_left_comm, mul_comm, J₃'_eq (x := y)]
  simpa [hJ3fun] using hC x hx

end MathlibExt.Geometry.SpherePacking.MagicFunction.b.Schwartz.J3Smooth

namespace MathlibExt.Geometry.SpherePacking.MagicFunction.b.SchwartzIntegrals

open scoped ContDiff Topology
open MathlibExt.Geometry.SpherePacking.MagicFunction
  MathlibExt.Geometry.SpherePacking.MagicFunction.b
  MathlibExt.Geometry.SpherePacking.MagicFunction.b.RealIntegrals
open Set Complex Real SchwartzMap MathlibExt.RadialSchwartz

/-- The Schwartz function $r \mapsto \chi(r)\,J_1'(r)$ on $\mathbb{R}$, where $J_1'$ is the integral
`RealIntegrals.J₁'` and $\chi$ is the smooth cutoff `cutoffC`, $\chi(r) = \sigma(2r + 1)$ with
Mathlib's `Real.smoothTransition` $\sigma$, so that $\chi(r) = 0$ for $r \le -1/2$ and $\chi(r) = 1$
for $r \ge 0$; it agrees with $J_1'$ on $[0, \infty)$. -/
public def J₁' : 𝓢(ℝ, ℂ) := MathlibExt.RadialSchwartz.fCutSchwartz (f := RealIntegrals.J₁')
  MagicFunction.b.Schwartz.J1Smooth.contDiff_J₁' MagicFunction.b.Schwartz.J1Smooth.decay_J₁'
/-- The Schwartz function $r \mapsto \chi(r)\,J_2'(r)$ on $\mathbb{R}$, where $J_2'$ is the integral
`RealIntegrals.J₂'` and $\chi$ is the smooth cutoff `cutoffC`, $\chi(r) = \sigma(2r + 1)$ with
Mathlib's `Real.smoothTransition` $\sigma$, so that $\chi(r) = 0$ for $r \le -1/2$ and $\chi(r) = 1$
for $r \ge 0$; it agrees with $J_2'$ on $[0, \infty)$. -/
public def J₂' : 𝓢(ℝ, ℂ) := MathlibExt.RadialSchwartz.fCutSchwartz (f := RealIntegrals.J₂')
  MagicFunction.b.Schwartz.J2Smooth.contDiff_J₂' MagicFunction.b.Schwartz.J2Smooth.decay_J₂'
/-- The Schwartz function $r \mapsto \chi(r)\,J_3'(r)$ on $\mathbb{R}$, where $J_3'$ is the integral
`RealIntegrals.J₃'` and $\chi$ is the smooth cutoff `cutoffC`, $\chi(r) = \sigma(2r + 1)$ with
Mathlib's `Real.smoothTransition` $\sigma$, so that $\chi(r) = 0$ for $r \le -1/2$ and $\chi(r) = 1$
for $r \ge 0$; it agrees with $J_3'$ on $[0, \infty)$. -/
public def J₃' : 𝓢(ℝ, ℂ) := MathlibExt.RadialSchwartz.fCutSchwartz (f := RealIntegrals.J₃')
  MagicFunction.b.Schwartz.J3Smooth.contDiff_J₃' MagicFunction.b.Schwartz.J3Smooth.decay_J₃'
/-- The Schwartz function $r \mapsto \chi(r)\,J_4'(r)$ on $\mathbb{R}$, where $J_4'$ is the integral
`RealIntegrals.J₄'` and $\chi$ is the smooth cutoff `cutoffC`, $\chi(r) = \sigma(2r + 1)$ with
Mathlib's `Real.smoothTransition` $\sigma$, so that $\chi(r) = 0$ for $r \le -1/2$ and $\chi(r) = 1$
for $r \ge 0$; it agrees with $J_4'$ on $[0, \infty)$. -/
public def J₄' : 𝓢(ℝ, ℂ) := MathlibExt.RadialSchwartz.fCutSchwartz (f := RealIntegrals.J₄')
  MagicFunction.b.Schwartz.J4Smooth.contDiff_J₄' MagicFunction.b.Schwartz.J4Smooth.decay_J₄'
/-- The Schwartz function $r \mapsto \chi(r)\,J_5'(r)$ on $\mathbb{R}$, where $J_5'$ is the integral
`RealIntegrals.J₅'` and $\chi$ is the smooth cutoff `cutoffC`, $\chi(r) = \sigma(2r + 1)$ with
Mathlib's `Real.smoothTransition` $\sigma$, so that $\chi(r) = 0$ for $r \le -1/2$ and $\chi(r) = 1$
for $r \ge 0$; it agrees with $J_5'$ on $[0, \infty)$. -/
public def J₅' : 𝓢(ℝ, ℂ) := MathlibExt.RadialSchwartz.fCutSchwartz (f := RealIntegrals.J₅')
  MagicFunction.b.Schwartz.J5Smooth.contDiff_J₅' MagicFunction.b.Schwartz.J5Smooth.decay_J₅'

private theorem J₆'_smooth_aux :
    ContDiff ℝ ∞ (fun r ↦ MathlibExt.RadialSchwartz.cutoffC r * RealIntegrals.J₆' r) := by
  simpa using (MathlibExt.RadialSchwartz.contDiff_cutoffC_mul_of_contDiffOn_Ioi_neg1
    (f := RealIntegrals.J₆') MagicFunction.b.Schwartz.J6Smooth.contDiffOn_J₆'_Ioi_neg1)

/-- The Schwartz function $r \mapsto \chi(r)\,J_6'(r)$ on $\mathbb{R}$, where $J_6'$ is the integral
`RealIntegrals.J₆'` and $\chi$ is the smooth cutoff `cutoffC`, $\chi(r) = \sigma(2r + 1)$ with
Mathlib's `Real.smoothTransition` $\sigma$, so that $\chi(r) = 0$ for $r \le -1/2$ and $\chi(r) = 1$
for $r \ge 0$; it agrees with $J_6'$ on $[0, \infty)$. -/
public def J₆' : 𝓢(ℝ, ℂ) where
  toFun := MathlibExt.RadialSchwartz.fCut MagicFunction.b.RealIntegrals.J₆'
  smooth' := J₆'_smooth_aux
  decay' := by
    exact (MathlibExt.RadialSchwartz.cutoffC_mul_decay_of_nonneg_of_contDiff
      (f := MagicFunction.b.RealIntegrals.J₆') (hg_smooth := J₆'_smooth_aux)
      MagicFunction.b.Schwartz.J6Smooth.decay_J₆')

/-- The Schwartz function $x \mapsto J_1'(\lVert x\rVert^2)$ on $\mathbb{R}^8$, where $J_1'$ is the
Schwartz function `SchwartzIntegrals.J₁'`; it equals the integral `RealIntegrals.J₁'` at
$\lVert x\rVert^2$. -/
@[expose] public def J₁ : 𝓢(EuclideanSpace ℝ (Fin 8), ℂ) :=
  schwartzMap_multidimensional_of_schwartzMap_real _ J₁'
/-- The Schwartz function $x \mapsto J_2'(\lVert x\rVert^2)$ on $\mathbb{R}^8$, where $J_2'$ is the
Schwartz function `SchwartzIntegrals.J₂'`; it equals the integral `RealIntegrals.J₂'` at
$\lVert x\rVert^2$. -/
@[expose] public def J₂ : 𝓢(EuclideanSpace ℝ (Fin 8), ℂ) :=
  schwartzMap_multidimensional_of_schwartzMap_real _ J₂'
/-- The Schwartz function $x \mapsto J_3'(\lVert x\rVert^2)$ on $\mathbb{R}^8$, where $J_3'$ is the
Schwartz function `SchwartzIntegrals.J₃'`; it equals the integral `RealIntegrals.J₃'` at
$\lVert x\rVert^2$. -/
@[expose] public def J₃ : 𝓢(EuclideanSpace ℝ (Fin 8), ℂ) :=
  schwartzMap_multidimensional_of_schwartzMap_real _ J₃'
/-- The Schwartz function $x \mapsto J_4'(\lVert x\rVert^2)$ on $\mathbb{R}^8$, where $J_4'$ is the
Schwartz function `SchwartzIntegrals.J₄'`; it equals the integral `RealIntegrals.J₄'` at
$\lVert x\rVert^2$. -/
@[expose] public def J₄ : 𝓢(EuclideanSpace ℝ (Fin 8), ℂ) :=
  schwartzMap_multidimensional_of_schwartzMap_real _ J₄'
/-- The Schwartz function $x \mapsto J_5'(\lVert x\rVert^2)$ on $\mathbb{R}^8$, where $J_5'$ is the
Schwartz function `SchwartzIntegrals.J₅'`; it equals the integral `RealIntegrals.J₅'` at
$\lVert x\rVert^2$. -/
@[expose] public def J₅ : 𝓢(EuclideanSpace ℝ (Fin 8), ℂ) :=
  schwartzMap_multidimensional_of_schwartzMap_real _ J₅'
/-- The Schwartz function $x \mapsto J_6'(\lVert x\rVert^2)$ on $\mathbb{R}^8$, where $J_6'$ is the
Schwartz function `SchwartzIntegrals.J₆'`; it equals the integral `RealIntegrals.J₆'` at
$\lVert x\rVert^2$. -/
@[expose] public def J₆ : 𝓢(EuclideanSpace ℝ (Fin 8), ℂ) :=
  schwartzMap_multidimensional_of_schwartzMap_real _ J₆'

/-- For real $r \ge 0$, the Schwartz function `J₁'` takes the value $J_1'(r)$ of the integral
`RealIntegrals.J₁'`. -/
@[simp] public lemma J₁'_apply_of_nonneg (r : ℝ) (hr : 0 ≤ r) :
    (J₁' : ℝ → ℂ) r = RealIntegrals.J₁' r := fCut_apply_of_nonneg _ hr
/-- For real $r \ge 0$, the Schwartz function `J₂'` takes the value $J_2'(r)$ of the integral
`RealIntegrals.J₂'`. -/
@[simp] public lemma J₂'_apply_of_nonneg (r : ℝ) (hr : 0 ≤ r) :
    (J₂' : ℝ → ℂ) r = RealIntegrals.J₂' r := fCut_apply_of_nonneg _ hr
/-- For real $r \ge 0$, the Schwartz function `J₃'` takes the value $J_3'(r)$ of the integral
`RealIntegrals.J₃'`. -/
@[simp] public lemma J₃'_apply_of_nonneg (r : ℝ) (hr : 0 ≤ r) :
    (J₃' : ℝ → ℂ) r = RealIntegrals.J₃' r := fCut_apply_of_nonneg _ hr
/-- For real $r \ge 0$, the Schwartz function `J₄'` takes the value $J_4'(r)$ of the integral
`RealIntegrals.J₄'`. -/
@[simp] public lemma J₄'_apply_of_nonneg (r : ℝ) (hr : 0 ≤ r) :
    (J₄' : ℝ → ℂ) r = RealIntegrals.J₄' r := fCut_apply_of_nonneg _ hr
/-- For real $r \ge 0$, the Schwartz function `J₅'` takes the value $J_5'(r)$ of the integral
`RealIntegrals.J₅'`. -/
@[simp] public lemma J₅'_apply_of_nonneg (r : ℝ) (hr : 0 ≤ r) :
    (J₅' : ℝ → ℂ) r = RealIntegrals.J₅' r := fCut_apply_of_nonneg _ hr
/-- For real $r \ge 0$, the Schwartz function `J₆'` takes the value $J_6'(r)$ of the integral
`RealIntegrals.J₆'`. -/
@[simp] public lemma J₆'_apply_of_nonneg (r : ℝ) (hr : 0 ≤ r) :
    (J₆' : ℝ → ℂ) r = RealIntegrals.J₆' r := fCut_apply_of_nonneg _ hr

end MathlibExt.Geometry.SpherePacking.MagicFunction.b.SchwartzIntegrals
namespace MathlibExt.Geometry.SpherePacking.MagicFunction.FourierEigenfunctions

open SchwartzMap MathlibExt.RadialSchwartz
  MathlibExt.Geometry.SpherePacking.MagicFunction.b.SchwartzIntegrals

/-- The Schwartz function $J_1' + J_2' + J_3' + J_4' + J_5' + J_6'$ on $\mathbb{R}$ (the Schwartz
functions `SchwartzIntegrals.J₁'`, …, `SchwartzIntegrals.J₆'`), the radial profile of the $-1$
Fourier eigenfunction $b$ [Via, (52)]; on $[0, \infty)$ it agrees with the sum of the integrals
`RealIntegrals.J₁'`, …, `RealIntegrals.J₆'`. -/
@[expose] public def b' : 𝓢(ℝ, ℂ) :=
  J₁' + J₂' + J₃' + J₄' + J₅' + J₆'

/-- The $-1$ Fourier eigenfunction $b$ of [Via, (52)], as a radial Schwartz function on
$\mathbb{R}^8$: $b(x) = b'(\lVert x\rVert^2)$ with $b'$ the Schwartz function `b'`. -/
@[expose] public def b : 𝓢(EuclideanSpace ℝ (Fin 8), ℂ) :=
  schwartzMap_multidimensional_of_schwartzMap_real (EuclideanSpace ℝ (Fin 8)) b'

/-- Expand `b` as a sum of `MagicFunction.b.RadialFunctions.J₁`-`J₆`. -/
private theorem b_eq_sum_integrals_RadialFunctions : b =
    MagicFunction.b.RadialFunctions.J₁ + MagicFunction.b.RadialFunctions.J₂ +
      MagicFunction.b.RadialFunctions.J₃ + MagicFunction.b.RadialFunctions.J₄ +
      MagicFunction.b.RadialFunctions.J₅ + MagicFunction.b.RadialFunctions.J₆ := by
  ext x
  simp [b, b', MagicFunction.b.RadialFunctions.J₁, MagicFunction.b.RadialFunctions.J₂,
    MagicFunction.b.RadialFunctions.J₃, MagicFunction.b.RadialFunctions.J₄,
    MagicFunction.b.RadialFunctions.J₅, MagicFunction.b.RadialFunctions.J₆,
    sq_nonneg ‖x‖, add_assoc]

end MathlibExt.Geometry.SpherePacking.MagicFunction.FourierEigenfunctions

end

/-! ## Special values for `b`, notably `b 0 = 0`. -/

namespace MathlibExt.Geometry.SpherePacking.MagicFunction.b.SpecialValuesProof

open scoped UpperHalfPlane Topology
open Set SchwartzMap Real Complex Filter UpperHalfPlane ModularForm
  MathlibExt.Geometry.SpherePacking.MagicFunction.FourierEigenfunctions
  MathlibExt.Geometry.SpherePacking.MagicFunction.b.RealIntegrals
  MathlibExt.Geometry.SpherePacking.MagicFunction.b.RadialFunctions
  MathlibExt.Geometry.SpherePacking.MagicFunction.Parametrisations

local notation "ℝ⁸" => EuclideanSpace ℝ (Fin 8)

lemma J₁'_J₃_eq_neg_J₅'_zero : J₁' (0 : ℝ) + J₃' 0 = -J₅' 0 := by
  have hI (z : ℝ → ℂ) (hz : ∀ t ∈ Icc (0 : ℝ) 1, ψT' (z t) = ψI' (z₅' t)) :
      (∫ t in (0 : ℝ)..1, (Complex.I : ℂ) * ψT' (z t)) =
        ∫ t in (0 : ℝ)..1, (Complex.I : ℂ) * ψI' (z₅' t) :=
    intervalIntegral.integral_congr fun t ht => by
      simp [hz t (by simpa [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using ht)]
  have hJ1 : J₁' (0 : ℝ) = ∫ t in (0 : ℝ)..1, (Complex.I : ℂ) * ψI' (z₅' t) := by
    simpa [J₁'] using hI z₁' fun t => MagicFunction.b.PsiParamRelations.ψT'_z₁'_eq_ψI'_z₅' (t := t)
  have hJ3 : J₃' (0 : ℝ) = ∫ t in (0 : ℝ)..1, (Complex.I : ℂ) * ψI' (z₅' t) := by
    simpa [J₃'] using hI z₃' fun t => MagicFunction.b.PsiParamRelations.ψT'_z₃'_eq_ψI'_z₅' (t := t)
  simp [hJ1, hJ3, show J₅' (0 : ℝ) = (-2 : ℂ) *
    ∫ t in (0 : ℝ)..1, (Complex.I : ℂ) * ψI' (z₅' t) by simp [J₅']]; ring

lemma ψT'_z₂'_eq_ψI'_add_one (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    ψT' (z₂' t) = ψI' ((t : ℂ) + Complex.I) := by
  have hz2 : 0 < (z₂' t).im := im_z₂'_pos (t := t) (by simpa using ht)
  simpa [ψT', ψI', hz2, show ((1 : ℝ) +ᵥ ⟨z₂' t, hz2⟩ : ℍ) = ⟨(t : ℂ) + Complex.I, by simp⟩ by
    ext1; simp [z₂'_eq_of_mem (t := t) ht, add_left_comm, add_comm]] using
    (show ψT ⟨z₂' t, hz2⟩ = ψI ((1 : ℝ) +ᵥ ⟨z₂' t, hz2⟩) by simp [ψT, modular_slash_T_apply])

lemma ψS'_add_one (t : ℝ) (ht : 0 < t) :
    ψS' ((1 : ℂ) + t * Complex.I) = -ψS' (t * Complex.I) := by
  have hz0 : 0 < (t * Complex.I).im := by simpa using ht
  have hz1 : 0 < ((1 : ℂ) + t * Complex.I).im := by simpa using ht
  let z0H : ℍ := ⟨t * Complex.I, hz0⟩
  simpa [ψS', hz0, hz1, ht, z0H, show ((1 : ℝ) +ᵥ z0H : ℍ) = ⟨(1 : ℂ) + t * Complex.I, hz1⟩ by
    ext1; simp [z0H, add_comm]] using show ψS ((1 : ℝ) +ᵥ z0H) = -ψS z0H by
      simpa [modular_slash_T_apply] using congrArg (fun F : ℍ → ℂ => F z0H) ψS_slash_T

lemma integrableOn_ψS'_vertical_left :
    MeasureTheory.IntegrableOn (fun t : ℝ => ψS' (t * Complex.I)) (Ioi (1 : ℝ))
      MeasureTheory.volume := by
  rcases MagicFunction.b.PsiBounds.PsiExpBounds.exists_bound_norm_ψS_resToImagAxis_exp_Ici_one with
    ⟨C0, hC0⟩
  let C : ℝ := max C0 0
  have hC : ∀ t : ℝ, 1 ≤ t → ‖ψS.resToImagAxis t‖ ≤ C * Real.exp (-Real.pi * t) :=
    fun t ht => (hC0 t ht).trans (by gcongr; exact le_max_left _ _)
  have hEq : ∀ t : ℝ, 0 < t → ψS' (t * Complex.I) = ψS.resToImagAxis t := fun t ht0 => by
    simp [ψS', Function.resToImagAxis, ht0, mul_comm]
  refine MeasureTheory.Integrable.mono' (μ := MeasureTheory.volume.restrict (Ioi (1 : ℝ)))
    (by simpa [mul_assoc] using
      ((exp_neg_integrableOn_Ioi (a := (1 : ℝ)) (b := Real.pi) Real.pi_pos).const_mul C))
    ((((Function.continuousOn_resToImagAxis_Ici_one_of (F := ψS)
          MagicFunction.b.PsiBounds.continuous_ψS).mono Set.Ioi_subset_Ici_self).congr
        fun t ht => hEq t (lt_trans (by norm_num) ht)).aestronglyMeasurable measurableSet_Ioi) <|
    MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => by
      simpa [hEq t (lt_trans (by norm_num) ht)] using hC t ht.le

/-- `J₂'(0) + J₄'(0)` equals `∫₀¹ ψS'(t + i) dt` via the parametrisations `z₂'`, `z₄'`,
the reflection identity `J₄' = -∫₀¹ ψT'(t + i)`, and the additive relation
`ψI = ψT + ψS`. -/
private lemma J2'_add_J4'_zero_eq :
    J₂' (0 : ℝ) + J₄' 0 = ∫ t in (0 : ℝ)..1, ψS' ((t : ℂ) + Complex.I) := by
  have hJ2 : J₂' (0 : ℝ) = ∫ t in (0 : ℝ)..1, ψI' ((t : ℂ) + Complex.I) := by
    simp only [J₂']; exact intervalIntegral.integral_congr fun t ht => by
      simp [ψT'_z₂'_eq_ψI'_add_one (t := t)
        (by simpa [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using ht)]
  have hJ4 : J₄' (0 : ℝ) = -∫ t in (0 : ℝ)..1, ψT' ((t : ℂ) + Complex.I) := by
    rw [show J₄' (0 : ℝ) = ∫ t in (0 : ℝ)..1, (-1 : ℂ) * ψT' (z₄' t) by simp [J₄']]
    have hEq :
        (∫ t in (0 : ℝ)..1, (-1 : ℂ) * ψT' (z₄' t)) =
          ∫ t in (0 : ℝ)..1, (-1 : ℂ) * ψT' ((1 - t : ℂ) + Complex.I) :=
      intervalIntegral.integral_congr fun t ht => by
        have htIcc : t ∈ Icc (0 : ℝ) 1 := by
          simpa [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using ht
        simp [show z₄' t = (1 - (t : ℂ)) + Complex.I by simpa using z₄'_eq_of_mem htIcc]
    let f : ℝ → ℂ := fun u => ψT' ((u : ℂ) + Complex.I)
    rw [hEq]
    trans ((-1 : ℂ) * ∫ t in (0 : ℝ)..1, ψT' ((1 - t : ℂ) + Complex.I))
    · exact intervalIntegral.integral_const_mul (-1 : ℂ) _
    rw [(intervalIntegral.integral_congr fun t _ => by
          simp [f, show ((1 - t : ℝ) : ℂ) = (1 - t : ℂ) by push_cast; ring] :
            (∫ t in (0 : ℝ)..1, ψT' ((1 - t : ℂ) + Complex.I)) = ∫ t in (0 : ℝ)..1, f (1 - t)),
        (by simp : (∫ t in (0 : ℝ)..1, f (1 - t)) = ∫ t in (0 : ℝ)..1, f t), neg_one_mul]
  have hrel : ∀ t : ℝ, ψI' ((t : ℂ) + Complex.I) - ψT' ((t : ℂ) + Complex.I) =
        ψS' ((t : ℂ) + Complex.I) := fun t =>
    sub_eq_of_eq_add' <| by
      have hz : 0 < (((t : ℂ) + Complex.I).im) := by simp
      simpa [ψI', ψT', ψS', hz] using
        congrArg (fun F : ℍ → ℂ => F ⟨(t : ℂ) + Complex.I, hz⟩) ψI_eq_add_ψT_ψS
  have hAddI : Continuous fun t : ℝ => (⟨(t : ℂ) + Complex.I, by simp⟩ : ℍ) :=
    Continuous.upperHalfPlaneMk (by fun_prop) (fun _ => by simp)
  simpa [hJ2, hJ4, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
    (intervalIntegral.integral_sub (μ := MeasureTheory.volume) (a := 0) (b := 1)
      ((by simpa [ψI', Function.comp_def] using
          MagicFunction.b.PsiBounds.continuous_ψI.comp hAddI :
            Continuous fun t : ℝ => ψI' ((t : ℂ) + Complex.I)).intervalIntegrable _ _)
      ((by simpa [ψT', Function.comp_def] using
          MagicFunction.b.PsiBounds.continuous_ψT.comp hAddI :
            Continuous fun t : ℝ => ψT' ((t : ℂ) + Complex.I)).intervalIntegrable _ _)).symm.trans
      (intervalIntegral.integral_congr fun t _ => hrel t)

/-- `ψS ∘ ofComplex` is holomorphic on the open upper half plane (where `ofComplex` is the
canonical lift). The factor decomposition `ψS = 128·((H₄-H₂)/H₃² - (H₂+H₃)/H₄²)` makes this
an immediate consequence of modularity of `H₂, H₃, H₄`. -/
private lemma differentiableOn_ψS_ofComplex :
    DifferentiableOn ℂ (fun z : ℂ => ψS (UpperHalfPlane.ofComplex z)) {z : ℂ | 0 < z.im} := by
  have hH2 := (UpperHalfPlane.mdifferentiable_iff (f := H₂)).1 mdifferentiable_H₂
  have hH3 := (UpperHalfPlane.mdifferentiable_iff (f := H₃)).1 mdifferentiable_H₃
  have hH4 := (UpperHalfPlane.mdifferentiable_iff (f := H₄)).1 mdifferentiable_H₄
  refine (DifferentiableOn.const_mul
      (((hH4.sub hH2).div (hH3.pow 2) (fun _ _ => pow_ne_zero 2 (H₃_ne_zero _))).sub
        ((hH2.add hH3).div (hH4.pow 2) (fun _ _ => pow_ne_zero 2 (H₄_ne_zero _))))
      (128 : ℂ)).congr fun z _ => ?_
  simpa [show (H₂_MF : ℍ → ℂ) = H₂ from rfl, show (H₃_MF : ℍ → ℂ) = H₃ from rfl,
    show (H₄_MF : ℍ → ℂ) = H₄ from rfl] using
    congrArg (fun f : ℍ → ℂ => f (UpperHalfPlane.ofComplex z)) ψS_eq'

/-- `ψS'` is continuous on the closed strip `[0,1] × [1,∞)`. -/
private lemma continuousOn_ψS'_strip :
    ContinuousOn ψS' (Set.uIcc (0 : ℝ) 1 ×ℂ (Ici (1 : ℝ))) := by
  have hsubset : (Set.uIcc (0 : ℝ) 1 ×ℂ (Ici (1 : ℝ))) ⊆ {z : ℂ | 0 < z.im} := fun z hz =>
    lt_of_lt_of_le (by norm_num) (by simpa [mem_Ici] using hz.2 : (1 : ℝ) ≤ z.im)
  refine (differentiableOn_ψS_ofComplex.continuousOn.mono hsubset).congr fun z hz => ?_
  have hz' : 0 < z.im := hsubset hz
  simp [ψS', hz', UpperHalfPlane.ofComplex_apply_of_im_pos hz']

/-- `ψS'` is differentiable at every interior point of the strip `(0,1) × (1,∞)`. -/
private lemma differentiableAt_ψS'_strip :
    ∀ z ∈ ((Ioo (min (0 : ℝ) 1) (max (0 : ℝ) 1)) ×ℂ (Ioi (1 : ℝ))) \ (∅ : Set ℂ),
      DifferentiableAt ℂ ψS' z := fun z hz => by
  have hzpos : 0 < z.im := lt_trans (by norm_num)
    (by simpa [mem_Ioi] using hz.1.2 : (1 : ℝ) < z.im)
  refine ((differentiableOn_ψS_ofComplex z hzpos).differentiableAt
    (isOpen_upperHalfPlaneSet.mem_nhds hzpos)).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds hzpos] with w hw
  simp [ψS', hw, UpperHalfPlane.ofComplex_apply_of_im_pos hw]

open Complex MathlibExt.RadialSchwartz in
/-- The rectangle integral of `ψS'` over the strip `[0,1] × [1,∞)` vanishes by Cauchy's theorem. -/
private lemma integral_ψS'_rect_eq_zero :
    (∫ (x : ℝ) in (0 : ℝ)..1, ψS' (x + (1 : ℝ) * Complex.I)) +
        (Complex.I • ∫ (t : ℝ) in Ioi (1 : ℝ), ψS' ((1 : ℂ) + t * Complex.I)) -
          (Complex.I • ∫ (t : ℝ) in Ioi (1 : ℝ), ψS' ((0 : ℂ) + t * Complex.I)) = 0 := by
  simpa [min_eq_left (zero_le_one : (0 : ℝ) ≤ 1), max_eq_right (zero_le_one : (0 : ℝ) ≤ 1)] using
  (integral_boundary_open_rect_eq_zero_of_differentiable_on_off_countable_of_integrable_on
      (y := (1 : ℝ)) (f := ψS') (x₁ := (0 : ℝ)) (x₂ := (1 : ℝ)) continuousOn_ψS'_strip
      (s := (∅ : Set ℂ)) (by simp) differentiableAt_ψS'_strip
      (by simpa using integrableOn_ψS'_vertical_left)
      (by
        simpa [MeasureTheory.IntegrableOn] using (integrableOn_ψS'_vertical_left.neg).congr
          (MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => by
            simp [ψS'_add_one t (lt_trans (by norm_num) ht)] :
            (fun t : ℝ => -ψS' (t * Complex.I)) =ᵐ[MeasureTheory.volume.restrict (Ioi (1 : ℝ))]
              fun t : ℝ => ψS' ((1 : ℂ) + t * Complex.I))) (fun ε hε => by
        obtain ⟨M, hM⟩ := eventually_atImInfty.1 (show ∀ᶠ z in UpperHalfPlane.atImInfty,
          ‖ψS z‖ < ε by simpa [dist_eq_norm] using
            (Metric.tendsto_nhds.1 MagicFunction.b.PsiBounds.tendsto_ψS_atImInfty) ε hε)
        refine ⟨max M 1, fun z hz => ?_⟩
        have hzpos : 0 < z.im := lt_of_lt_of_le (by norm_num) hz
        simpa [ψS', hzpos] using hM ⟨z, hzpos⟩ ((le_max_left _ _).trans hz)))

/-- `J₆' 0 = -2 * I • ∫ ψS' (t I)` via parametrisation of `z₆'`. -/
private lemma J₆'_zero_eq :
    J₆' (0 : ℝ) =
      (-2 : ℂ) * (Complex.I • ∫ (t : ℝ) in Ioi (1 : ℝ), ψS' (t * Complex.I)) := by
  rw [show J₆' (0 : ℝ) = (-2 : ℂ) *
      ∫ t in Set.Ici (1 : ℝ), (Complex.I : ℂ) * ψS' (z₆' t) by simp [J₆'],
    MeasureTheory.integral_Ici_eq_integral_Ioi,
    MeasureTheory.integral_congr_ae (g := fun t : ℝ => (Complex.I : ℂ) * ψS' (t * Complex.I))
      (MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => by
        simp [Parametrisations.z₆'_eq_of_mem (t := t)
          (le_of_lt (by simpa [Set.mem_Ioi] using ht)), mul_comm])]
  rw [smul_eq_mul, MeasureTheory.integral_const_mul]

lemma J₂'_J₄_eq_neg_J₆'_zero : J₂' (0 : ℝ) + J₄' 0 = -J₆' 0 := by
  have hright : (∫ (t : ℝ) in Ioi (1 : ℝ), ψS' ((1 : ℂ) + t * Complex.I)) =
      -∫ (t : ℝ) in Ioi (1 : ℝ), ψS' (t * Complex.I) := by
    simpa [MeasureTheory.integral_neg] using MeasureTheory.integral_congr_ae
      (g := fun t : ℝ => -ψS' (t * Complex.I))
      (MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => by
        simp [ψS'_add_one t (lt_trans (by norm_num) ht)])
  have hhor : (∫ (x : ℝ) in (0 : ℝ)..1, ψS' ((x : ℂ) + Complex.I)) -
      (2 : ℂ) * (Complex.I • ∫ (t : ℝ) in Ioi (1 : ℝ), ψS' (t * Complex.I)) = 0 := by
    simpa [two_mul, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, smul_neg]
      using show (∫ (x : ℝ) in (0 : ℝ)..1, ψS' (x + (1 : ℝ) * Complex.I)) +
        (Complex.I • (-∫ (t : ℝ) in Ioi (1 : ℝ), ψS' (t * Complex.I))) -
          (Complex.I • ∫ (t : ℝ) in Ioi (1 : ℝ), ψS' (t * Complex.I)) = 0 by
        simpa [hright] using integral_ψS'_rect_eq_zero
  exact J2'_add_J4'_zero_eq.trans (eq_neg_of_add_eq_zero_left (by
    simp [show (∫ (x : ℝ) in (0 : ℝ)..1, ψS' ((x : ℂ) + Complex.I)) =
        (2 : ℂ) * (Complex.I • ∫ (t : ℝ) in Ioi (1 : ℝ), ψS' (t * Complex.I)) by
      simpa [sub_eq_zero] using hhor, J₆'_zero_eq]))

theorem b_zero : MagicFunction.FourierEigenfunctions.b (0 : ℝ⁸) = 0 := by
  rw [show MagicFunction.FourierEigenfunctions.b (0 : ℝ⁸) =
      J₁' (0 : ℝ) + J₂' 0 + J₃' 0 + J₄' 0 + J₅' 0 + J₆' 0 from by
    open MathlibExt.Geometry.SpherePacking.MagicFunction.b.RadialFunctions in
    simpa [J₁, J₂, J₃, J₄, J₅, J₆] using congrArg (fun f : ℝ⁸ → ℂ => f (0 : ℝ⁸))
      MagicFunction.FourierEigenfunctions.b_eq_sum_integrals_RadialFunctions]
  linear_combination J₂'_J₄_eq_neg_J₆'_zero + J₁'_J₃_eq_neg_J₅'_zero

end MathlibExt.Geometry.SpherePacking.MagicFunction.b.SpecialValuesProof

namespace MathlibExt.Geometry.SpherePacking.MagicFunction.b.SpecialValues

open MathlibExt.Geometry.SpherePacking.MagicFunction.FourierEigenfunctions

/-- The magic function $b$ vanishes at the origin: $b(0) = 0$ [Via, Proposition 8, (61)]. -/
public theorem b_zero : b 0 = 0 := by
  simpa using MagicFunction.b.SpecialValuesProof.b_zero

end MathlibExt.Geometry.SpherePacking.MagicFunction.b.SpecialValues

