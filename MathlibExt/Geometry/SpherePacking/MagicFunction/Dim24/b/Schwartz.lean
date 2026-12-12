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
Changes made: ported to Lean 4.36 and Mathlib fc4f59e5; adapted to dimension 24 and weight `-10`
(the kernels of Cohn, Kumar, Miller, Radchenko and Viazovska); moved the namespaces into
`MathlibExt.Geometry.SpherePacking.Dim24`; reused the dimension-free lemmas of the 8-dimensional
port by import; adapted the proofs to the current Mathlib API.
-/

module

public import MathlibExt.Analysis.Distribution.RadialSchwartzCutoff
public import MathlibExt.Geometry.SpherePacking.MagicFunction.Dim24.b.PsiBounds
public import MathlibExt.Geometry.SpherePacking.MagicFunction.Dim8.b.Schwartz
public import MathlibExt.Geometry.SpherePacking.MagicFunction.Measure
import MathlibExt.NumberTheory.ModularForms.SlashGenerators.Generators
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-!
# The `-1` eigenfunction `b` in dimension 24 is a Schwartz function

We show that the six contour pieces `J₁', …, J₆'` of the radial profile of the `-1` eigenfunction
`b` of Cohn, Kumar, Miller, Radchenko and Viazovska [CKMRV, Lemma 3.1] are smooth with Schwartz
decay on `[0, ∞)`, and assemble `b` as a Schwartz function on `ℝ²⁴`. As in [CKMRV] ("essentially
the same estimates prove that it is a Schwartz function"), the estimates are those of the
8-dimensional case with the weight `-2` replaced by `-10`: near the cusps `±1` and `0` the
kernels are rewritten as `ψ_S(i/t) (it)¹⁰`, and `ψ_S(it) = O(e^{-πt})`.

## Main definitions

* `b₂₄Radial`: the radial profile as a Schwartz function on `ℝ`.
* `b₂₄`: the `-1` eigenfunction, a Schwartz function on `ℝ²⁴`.

## Main statements

* `b₂₄_apply`: `b₂₄ x = b₂₄' (‖x‖²)`.
* `b₂₄_zero`: `b₂₄ 0 = 0`.

## References

* [CKMRV] H. Cohn, A. Kumar, S. D. Miller, D. Radchenko, M. Viazovska, *The sphere packing
  problem in dimension 24*, Ann. of Math. 185 (2017), arXiv:1603.06518, Section 3.
-/

open MathlibExt.ThetaConstants MathlibExt.Discriminant MathlibExt.SlashGenerators
  MathlibExt.ImaginaryAxis MathlibExt.QSeries

namespace MathlibExt.Geometry.SpherePacking.Dim24.b.Schwartz.J6Smooth

noncomputable section

open scoped Topology ContDiff
open Complex Real Set MeasureTheory Filter
  MathlibExt.Geometry.SpherePacking.MagicFunction.Parametrisations
  MathlibExt.Geometry.SpherePacking.Dim24.b.RealIntegrals
  MathlibExt.RadialSchwartz MathlibExt.Geometry.SpherePacking.Integration

def s : Set ℝ := Ioi (-1 : ℝ)

abbrev coeff (t : ℝ) : ℂ := SmoothIntegralIciOne.coeff t
abbrev g (x t : ℝ) : ℂ := SmoothIntegralIciOne.g (hf := ψS₂₄.resToImagAxis) x t
abbrev gN (n : ℕ) (x t : ℝ) : ℂ := SmoothIntegralIciOne.gN (hf := ψS₂₄.resToImagAxis) n x t

lemma gN_measurable (n : ℕ) (x : ℝ) : AEStronglyMeasurable (gN n x) (μIciOne) := by
  have hcoeff : Continuous coeff := by unfold coeff SmoothIntegralIciOne.coeff; fun_prop
  have hψ := Function.continuousOn_resToImagAxis_Ici_one_of (F := ψS₂₄) continuous_ψS₂₄
  refine (ContinuousOn.aestronglyMeasurable (μ := (volume : Measure ℝ))
    (s := Ici (1 : ℝ)) ?_ measurableSet_Ici).mono_measure (by simp [μIciOne])
  exact (hcoeff.pow n).continuousOn.mul
    (continuousOn_const.mul (hψ.mul ((continuous_const.mul hcoeff).cexp).continuousOn))

lemma gN_integrable (n : ℕ) (x : ℝ) (hx : x ∈ s) : Integrable (gN n x) μIciOne := by
  exact
    (integrable_gN_J6 (f := ψS₂₄.resToImagAxis)
      (hBound := exists_bound_norm_ψS₂₄_resToImagAxis_exp_Ici_one)
      (n := n) (x := x) hx (hmeas := gN_measurable (n := n) (x := x)))

def F (n : ℕ) (x : ℝ) : ℂ := ∫ t in Ici (1 : ℝ), gN n x t

/-- `G` incorporates the outer `-2` factor from the definition of `J₆'`. -/
def G (n : ℕ) (x : ℝ) : ℂ := (-2 : ℂ) * F n x

lemma hasDerivAt_F (n : ℕ) (x : ℝ) (hx : x ∈ s) :
    HasDerivAt (fun y : ℝ => F n y) (F (n + 1) x) x := by
  exact
    (SmoothIntegralIciOne.hasDerivAt_integral_gN
      (hf := ψS₂₄.resToImagAxis) (shift := (1 : ℝ))
      (exists_bound_norm_hf := by
        simpa [one_mul, mul_assoc] using exists_bound_norm_ψS₂₄_resToImagAxis_exp_Ici_one)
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
          (Complex.I : ℂ) * ψS₂₄' (z₆' t) * cexp (π * (Complex.I : ℂ) * x * (z₆' t))) =
        ∫ t in Ici (1 : ℝ), g x t := by
    refine integral_congr_ae <| (ae_restrict_iff' measurableSet_Ici).2 <| .of_forall fun t ht => ?_
    have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) ht
    have hz : z₆' t = (Complex.I : ℂ) * t := z₆'_eq_of_mem ht
    dsimp
    rw [show ψS₂₄' (z₆' t) = ψS₂₄.resToImagAxis t by
      simp [ψS₂₄', Function.resToImagAxis, hz, ht0, mul_comm],
      show cexp ((π : ℂ) * (Complex.I : ℂ) * (x : ℂ) * (z₆' t)) = cexp ((x : ℂ) * coeff t) from
        congrArg cexp (by simp [coeff, SmoothIntegralIciOne.coeff, hz]; ring_nf; simp)]
    simp [g, SmoothIntegralIciOne.g, Function.resToImagAxis, mul_assoc]
  simpa [G, F, gN, SmoothIntegralIciOne.gN, g, RealIntegrals.J₆', mul_assoc, mul_left_comm,
    mul_comm] using congrArg (fun J : ℂ => (-2 : ℂ) * J) hint

/-- The contour piece `RealIntegrals.J₆'`,
$J_6'(u) = -2 \int_1^\infty i\,\psi_S(it)\,e^{-\pi u t}\,dt$, is smooth ($C^\infty$) on the open
half-line $(-1, \infty)$. -/
public theorem contDiffOn_J₆'_Ioi_neg1 :
    ContDiffOn ℝ ∞ RealIntegrals.J₆' (Ioi (-1 : ℝ)) :=
  (by exact contDiffOn_const.mul (by simpa using
      (MathlibExt.contDiffOn_infty_of_hasDerivAt_succ (F := F) (s := s) isOpen_Ioi
        (fun n x hx => by simpa using (hasDerivAt_F (n := n) (x := x) hx)) 0)) :
    ContDiffOn ℝ ∞ (G 0) s).congr (fun x _ => J₆'_eq_G0 x)

/-- Pointwise a.e. bound on `‖gN n x t‖` for the `J₆'`-integral on `[1, ∞)`. -/
private lemma decay_J₆'_norm_gN_bound (n : ℕ) {x : ℝ} (hx : 0 ≤ x) {Cψ : ℝ} (hCψ0 : 0 ≤ Cψ)
    (hCψ : ∀ t : ℝ, 1 ≤ t → ‖ψS₂₄.resToImagAxis t‖ ≤ Cψ * Real.exp (-Real.pi * t)) :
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
    _ ≤ (Real.pi * t) ^ n * (‖ψS₂₄.resToImagAxis t‖ * Real.exp (-Real.pi * x * t)) := by
          gcongr ?_ * ?_
          · simp [coeff, SmoothIntegralIciOne.coeff_norm (t := t) ht]
          · simpa [g] using SmoothIntegralIciOne.g_norm_bound
              (hf := ψS₂₄.resToImagAxis) (x := x) (t := t)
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
    (hCψ : ∀ t : ℝ, 1 ≤ t → ‖ψS₂₄.resToImagAxis t‖ ≤ Cψ * Real.exp (-Real.pi * t)) :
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

/-- Schwartz decay of the contour piece $J_6'$ (`RealIntegrals.J₆'`) on $[0, \infty)$: for all
$k, n \in \mathbb{N}$ there is $C$ with $\lvert x\rvert^k \lVert D^n J_6'(x)\rVert \le C$ for every
real $x \ge 0$, where $D^n$ is the $n$-th iterated derivative. -/
public theorem decay_J₆' : ∀ (k n : ℕ),
    ∃ C, ∀ x : ℝ, 0 ≤ x → ‖x‖ ^ k * ‖iteratedFDeriv ℝ n RealIntegrals.J₆' x‖ ≤ C := fun k n => by
  obtain ⟨B, hB⟩ :=
    MathlibExt.RadialSchwartz.exists_bound_pow_mul_exp_neg_mul (k := k) (b := Real.pi) Real.pi_pos
  obtain ⟨Cψ, hCψ⟩ := exists_bound_norm_ψS₂₄_resToImagAxis_exp_Ici_one
  have hCψ0 : 0 ≤ Cψ := nonneg_of_mul_nonneg_left
      ((norm_nonneg _).trans (by simpa using hCψ 1 le_rfl : ‖ψS₂₄.resToImagAxis 1‖ ≤ Cψ * Real.exp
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

end MathlibExt.Geometry.SpherePacking.Dim24.b.Schwartz.J6Smooth

/-! ## Decay of `J₁'` and `J₅'`

Both `J₁'` and `J₅'` are obtained as `c · ∫₀¹ I · ψ(z t) · exp(π · I · x · z t) dt` for the
parametrisations `z₁'` / `z₅'` and Schwartz-side functions `ψT₂₄'` / `ψI₂₄'`. The parameter
measure, the coefficient, the integrands, the derivative integrals and the smoothness statement
`contDiff_of_eq_I0_smul`, together with its helper lemmas, are the dimension-free declarations of
the 8-dimensional port; this section proves the 24-dimensional decay bound. -/
namespace MathlibExt.Geometry.SpherePacking.Dim24.b.Schwartz.SmoothJ15Decay

noncomputable section

open scoped Interval Topology UpperHalfPlane
open Complex Real Set MeasureTheory Filter intervalIntegral
open MathlibExt.Geometry.SpherePacking.MagicFunction.Parametrisations
  MathlibExt.Geometry.SpherePacking.Dim24.b.RealIntegrals
  MathlibExt.Geometry.SpherePacking.Integration
  MathlibExt.Geometry.SpherePacking.Integration.DifferentiationUnderIntegral
  MathlibExt.RadialSchwartz
open MathlibExt.Geometry.SpherePacking.MagicFunction.b.Schwartz.SmoothJ15Common (coeff gN I
  coeff_norm_le hasDerivAt_integral_gN)

/-- Pointwise a.e. decay bound for the `J₁'/J₅'` integrand: each term decays like
`((2π)ⁿ · Cψ · t²) · exp(-2π√x)` (we bound the factor `t¹⁰` from the modular rewrite by `t²`
on `(0, 1)`). -/
private lemma decay_norm_gN_bound {ψ : ℂ → ℂ} {z : ℝ → ℂ} (hnorm : ∀ t : ℝ, ‖z t‖ ≤ 2)
    (him_eq : ∀ t ∈ Ioo (0 : ℝ) 1, (z t).im = t)
    (hψEq : ∀ t : ℝ, t ∈ Ioc (0 : ℝ) 1 →
      ψ (z t) = ψS₂₄.resToImagAxis (1 / t) * ((Complex.I : ℂ) * (t : ℂ)) ^ (10 : ℕ))
    (n : ℕ) {x : ℝ} (hx : 0 ≤ x) {Cψ : ℝ} (hCψ0 : 0 ≤ Cψ)
    (hCψ : ∀ t : ℝ, 1 ≤ t → ‖ψS₂₄.resToImagAxis t‖ ≤ Cψ * Real.exp (-Real.pi * t)) :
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
          ((MagicFunction.norm_modular_rewrite_Ioc_exp_bound (k := 10) (Cψ := Cψ) (ψS := ψS₂₄)
              (ψZ := ψ) (z := z) (hCψ := hCψ) (hEq := hψEq) (t := t)
              ⟨ht.1, le_of_lt ht.2⟩).trans (mul_le_mul_of_nonneg_left
                (pow_le_pow_of_le_one ht.1.le ht.2.le (by norm_num))
                (mul_nonneg hCψ0 (Real.exp_pos _).le)))
          hcexp :
      ‖gN ψ z n x t‖ ≤ ((2 * Real.pi) ^ n * Cψ * t ^ 2) *
        (Real.exp (-Real.pi * (1 / t)) * Real.exp (-Real.pi * x * t)))
    (by simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
      exp_neg_pi_div_mul_exp_neg_pi_mul_le (x := x) (t := t) hx ht.1 :
      Real.exp (-Real.pi * (1 / t)) * Real.exp (-Real.pi * x * t) ≤
        Real.exp (-2 * Real.pi * Real.sqrt x))
    (by positivity [hCψ0])

/-- Decay packaging: if `f = c • (I 0)`, then `f` has Schwartz-type polynomial-times-exponential
decay on `0 ≤ x`. -/
private theorem decay_of_eq_I0_smul {ψ : ℂ → ℂ} {z : ℝ → ℂ} (c : ℂ) {f : ℝ → ℂ}
    (hψz : ContinuousOn (fun t : ℝ => ψ (z t)) (Ioo (0 : ℝ) 1)) (hz : Continuous z)
    (hBound : ∃ M, ∀ t ∈ Ioo (0 : ℝ) 1, ‖ψ (z t)‖ ≤ M) (hnorm : ∀ t : ℝ, ‖z t‖ ≤ 2)
    (him_eq : ∀ t ∈ Ioo (0 : ℝ) 1, (z t).im = t)
    (hψEq : ∀ t : ℝ, t ∈ Ioc (0 : ℝ) 1 →
      ψ (z t) = ψS₂₄.resToImagAxis (1 / t) * ((Complex.I : ℂ) * (t : ℂ)) ^ (10 : ℕ))
    (hfEq : f = fun x : ℝ ↦ c * I ψ z 0 x) :
    ∀ (k n : ℕ), ∃ C, ∀ x : ℝ, 0 ≤ x → ‖x‖ ^ k * ‖iteratedFDeriv ℝ n f x‖ ≤ C := fun k n => by
  obtain ⟨B, hB⟩ := exists_bound_pow_mul_exp_neg_mul_sqrt k (b := 2*π) (by positivity)
  obtain ⟨Cψ, hCψ⟩ :=
    Dim24.b.exists_bound_norm_ψS₂₄_resToImagAxis_exp_Ici_one
  have hCψ0 : 0 ≤ Cψ :=
    nonneg_of_mul_nonneg_left
      ((norm_nonneg _).trans (by simpa using hCψ 1 le_rfl : ‖ψS₂₄.resToImagAxis 1‖ ≤ Cψ * Real.exp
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
    simpa [MagicFunction.b.Schwartz.SmoothJ15Common.I, Kn] using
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

end MathlibExt.Geometry.SpherePacking.Dim24.b.Schwartz.SmoothJ15Decay

/-! # Smooth J5: smoothness and decay bounds for `RealIntegrals.J₅'` via differentiation under
the integral sign. -/

namespace MathlibExt.Geometry.SpherePacking.Dim24.b.Schwartz.J5Smooth

noncomputable section

open scoped Interval Manifold Topology UpperHalfPlane MatrixGroups ModularForm
open Complex Real Set MeasureTheory Filter intervalIntegral UpperHalfPlane
  MathlibExt.RadialSchwartz
open MathlibExt.Geometry.SpherePacking.MagicFunction.Parametrisations
  MathlibExt.Geometry.SpherePacking.Dim24.b.RealIntegrals
  MathlibExt.Geometry.SpherePacking.Integration
  MathlibExt.Geometry.SpherePacking.Integration.DifferentiationUnderIntegral Matrix ModularGroup
open MathlibExt.Geometry.SpherePacking.MagicFunction.b.Schwartz
  ModularForm
  MathlibExt.Geometry.SpherePacking.Dim24.b.Schwartz

lemma continuousOn_ψI₂₄'_z₅' : ContinuousOn (fun t : ℝ => ψI₂₄' (z₅' t)) (Ioo (0 : ℝ) 1) := by
  refine continuousOn_iff_continuous_domRestrict.2 ?_
  have him : ∀ t : Ioo (0 : ℝ) 1, 0 < (z₅' (t : ℝ)).im := fun t =>
    im_z₅'_pos (t := (t : ℝ)) ⟨t.2.1, t.2.2.le⟩
  exact continuous_comp_upperHalfPlane_mk (ψT := ψI₂₄) (ψT' := ψI₂₄')
    Dim24.b.continuous_ψI₂₄ (z := fun t : Ioo (0 : ℝ) 1 => z₅' (t : ℝ))
    (continuous_z₅'.comp continuous_subtype_val) him (fun t => by simp [ψI₂₄', him t])

/-- For $0 < t \le 1$, $\psi_I(it) = \psi_S(i/t)\,(it)^{10}$, where $it$ is the point `z₅' t`
of the segment from $0$ to $i$. -/
public lemma ψI₂₄'_z₅'_eq (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) :
    ψI₂₄' (z₅' t) = ψS₂₄.resToImagAxis (1 / t) * ((Complex.I : ℂ) * (t : ℂ)) ^ (10 : ℕ) := by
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
  have hzcoe : (z : ℂ) = (Complex.I : ℂ) * (t : ℂ) := by simp [z, hz5]
  have h := congrFun ψS₂₄_slash_S z
  rw [Dim24.slash_neg_ten_S_apply, hsmul] at h
  rw [show ψI₂₄' (z₅' t) = ψI₂₄ z from by simp [ψI₂₄', hz_im, z], ← h, hzcoe]
  simp [Function.resToImagAxis, ht0]

lemma exists_bound_norm_ψI₂₄'_z₅' :
    ∃ M, ∀ t ∈ Ioo (0 : ℝ) 1, ‖ψI₂₄' (z₅' t)‖ ≤ M := by
  obtain ⟨M, hM⟩ := exists_bound_norm_ψS₂₄_resToImagAxis_Ici_one
  refine ⟨M, fun t ht => ?_⟩
  have ht0 : 0 < t := ht.1; have htle : t ≤ 1 := ht.2.le
  have hψS₂₄ : ‖ψS₂₄.resToImagAxis (1 / t)‖ ≤ M :=
    hM (1 / t) (by simpa using one_div_le_one_div_of_le ht0 htle)
  calc ‖ψI₂₄' (z₅' t)‖ ≤ M * t ^ 10 := by
        rw [ψI₂₄'_z₅'_eq (t := t) ⟨ht.1, htle⟩, norm_mul, norm_pow, norm_mul, Complex.norm_I,
          one_mul, Complex.norm_real, Real.norm_of_nonneg ht0.le]
        exact mul_le_mul_of_nonneg_right hψS₂₄ (pow_nonneg ht0.le _)
    _ ≤ M := by
      simpa using mul_le_mul_of_nonneg_left (pow_le_one₀ ht0.le htle)
        ((norm_nonneg _).trans hψS₂₄)

private lemma hfEq_J₅' : J₅' = fun x : ℝ ↦ (-2 : ℂ) * SmoothJ15Common.I ψI₂₄' z₅' 0 x := by
  funext x
  simp [SmoothJ15Common.I, SmoothJ15Common.gN, SmoothJ15Common.hf, SmoothJ15Common.coeff,
    μIoo01, RealIntegrals.J₅',
    DifferentiationUnderIntegral.gN, DifferentiationUnderIntegral.g,
    intervalIntegral_eq_integral_uIoc, zero_le_one, uIoc_of_le, integral_Ioc_eq_integral_Ioo,
    mul_assoc, mul_left_comm, mul_comm]

/-- The contour piece `RealIntegrals.J₅'`,
$J_5'(u) = -2 \int_0^1 i\,\psi_I(it)\,e^{-\pi u t}\,dt$, is smooth ($C^\infty$) on $\mathbb{R}$. -/
@[fun_prop] public theorem contDiff_J₅' : ContDiff ℝ (⊤ : ℕ∞) J₅' :=
  SmoothJ15Common.contDiff_of_eq_I0_smul (ψ := ψI₂₄') (z := z₅') (c := (-2 : ℂ))
    continuousOn_ψI₂₄'_z₅' continuous_z₅' exists_bound_norm_ψI₂₄'_z₅'
    (fun t => (norm_z₅'_le_one t).trans (by norm_num)) hfEq_J₅'

/-- Schwartz decay of the contour piece $J_5'$ (`RealIntegrals.J₅'`) on $[0, \infty)$: for all
$k, n \in \mathbb{N}$ there is $C$ with $\lvert x\rvert^k \lVert D^n J_5'(x)\rVert \le C$ for every
real $x \ge 0$, where $D^n$ is the $n$-th iterated derivative. -/
public theorem decay_J₅' :
    ∀ (k n : ℕ), ∃ C, ∀ x : ℝ, 0 ≤ x → ‖x‖ ^ k * ‖iteratedFDeriv ℝ n J₅' x‖ ≤ C :=
  SmoothJ15Decay.decay_of_eq_I0_smul (ψ := ψI₂₄') (z := z₅') (c := (-2 : ℂ))
    continuousOn_ψI₂₄'_z₅' continuous_z₅' exists_bound_norm_ψI₂₄'_z₅'
    (fun t => (norm_z₅'_le_one t).trans (by norm_num))
    (fun t ht => by simp [z₅'_eq_of_mem (t := t) (mem_Icc_of_Ioo ht)])
    ψI₂₄'_z₅'_eq hfEq_J₅'

end

end MathlibExt.Geometry.SpherePacking.Dim24.b.Schwartz.J5Smooth

namespace MathlibExt.Geometry.SpherePacking.Dim24.b.Schwartz.J1Smooth

noncomputable section

open scoped Interval Manifold Topology UpperHalfPlane MatrixGroups ModularForm
open Complex Real Set MeasureTheory Filter intervalIntegral UpperHalfPlane
open MathlibExt.Geometry.SpherePacking.MagicFunction.Parametrisations
  MathlibExt.Geometry.SpherePacking.Dim24.b.RealIntegrals
open Matrix ModularGroup ModularForm MathlibExt.Geometry.SpherePacking.Integration
  MathlibExt.Geometry.SpherePacking.Integration.DifferentiationUnderIntegral
  MathlibExt.RadialSchwartz
open MathlibExt.Geometry.SpherePacking.MagicFunction.b.Schwartz

/-- For $0 < t \le 1$, $\psi_T(-1 + it) = \psi_S(i/t)\,(it)^{10}$, where $-1 + it$ is the point
`z₁' t` of the segment from $-1$ to $-1 + i$. -/
public lemma ψT₂₄'_z₁'_eq (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) :
    ψT₂₄' (z₁' t) = ψS₂₄.resToImagAxis (1 / t) * ((Complex.I : ℂ) * (t : ℂ)) ^ (10 : ℕ) :=
  (Dim24.b.PsiParamRelations.ψT₂₄'_z₁'_eq_ψI₂₄'_z₅' t (mem_Icc_of_Ioc ht)).trans
    (Dim24.b.Schwartz.J5Smooth.ψI₂₄'_z₅'_eq t ht)

private lemma continuousOn_ψT₂₄'_z₁' : ContinuousOn (fun t : ℝ => ψT₂₄' (z₁' t)) (Ioo (0 : ℝ) 1) :=
  MagicFunction.continuousOn_ψT'_z₁'_of (k := 10) (ψS := ψS₂₄) (ψT' := ψT₂₄')
    (Function.continuousOn_resToImagAxis_Ici_one_of (F := ψS₂₄) continuous_ψS₂₄) ψT₂₄'_z₁'_eq

private lemma exists_bound_norm_ψT₂₄'_z₁' : ∃ M, ∀ t ∈ Ioo (0 : ℝ) 1, ‖ψT₂₄' (z₁' t)‖ ≤ M :=
  MagicFunction.exists_bound_norm_ψT'_z₁'_of (k := 10) (ψS := ψS₂₄) (ψT' := ψT₂₄')
    exists_bound_norm_ψS₂₄_resToImagAxis_Ici_one ψT₂₄'_z₁'_eq

private lemma hfEq_J₁' : J₁' = fun x : ℝ ↦ (1 : ℂ) * SmoothJ15Common.I ψT₂₄' z₁' 0 x := by
  funext x
  simp [SmoothJ15Common.I, SmoothJ15Common.gN, SmoothJ15Common.hf, SmoothJ15Common.coeff,
    μIoo01, RealIntegrals.J₁',
    DifferentiationUnderIntegral.g, DifferentiationUnderIntegral.gN,
    mul_assoc, mul_left_comm, mul_comm,
    intervalIntegral_eq_integral_uIoc, zero_le_one, uIoc_of_le, integral_Ioc_eq_integral_Ioo]

/-- The contour piece `RealIntegrals.J₁'`,
$J_1'(u) = \int_0^1 i\,\psi_T(-1 + it)\,e^{\pi i u (-1 + it)}\,dt$, is smooth ($C^\infty$) on
$\mathbb{R}$. -/
@[fun_prop] public theorem contDiff_J₁' : ContDiff ℝ (⊤ : ℕ∞) J₁' :=
  SmoothJ15Common.contDiff_of_eq_I0_smul (ψ := ψT₂₄') (z := z₁') (c := (1 : ℂ))
    continuousOn_ψT₂₄'_z₁' continuous_z₁' exists_bound_norm_ψT₂₄'_z₁' norm_z₁'_le_two hfEq_J₁'

/-- Schwartz decay of the contour piece $J_1'$ (`RealIntegrals.J₁'`) on $[0, \infty)$: for all
$k, n \in \mathbb{N}$ there is $C$ with $\lvert x\rvert^k \lVert D^n J_1'(x)\rVert \le C$ for every
real $x \ge 0$, where $D^n$ is the $n$-th iterated derivative. -/
public theorem decay_J₁' :
    ∀ (k n : ℕ), ∃ C, ∀ x : ℝ, 0 ≤ x → ‖x‖ ^ k * ‖iteratedFDeriv ℝ n J₁' x‖ ≤ C :=
  SmoothJ15Decay.decay_of_eq_I0_smul (ψ := ψT₂₄') (z := z₁') (c := (1 : ℂ))
    continuousOn_ψT₂₄'_z₁' continuous_z₁' exists_bound_norm_ψT₂₄'_z₁' norm_z₁'_le_two
    (fun t ht => by simp [z₁'_eq_of_mem (t := t) (mem_Icc_of_Ioo ht)])
    ψT₂₄'_z₁'_eq hfEq_J₁'

end

end MathlibExt.Geometry.SpherePacking.Dim24.b.Schwartz.J1Smooth

noncomputable section

namespace MathlibExt.Geometry.SpherePacking.Dim24.b.Schwartz.SmoothJ24Common

open scoped Interval UpperHalfPlane

open Complex Real Set MeasureTheory Filter intervalIntegral
open MathlibExt.RadialSchwartz

open MathlibExt.Geometry.SpherePacking.MagicFunction.b.Schwartz.SmoothJ24Common
  (coeff coeff_norm_le)

private lemma continuous_ψT₂₄'_comp {z : ℝ → ℂ} (hz : Continuous z) (him : ∀ t : ℝ, 0 < (z t).im) :
    Continuous fun t : ℝ => ψT₂₄' (z t) := by
  refine MathlibExt.Geometry.SpherePacking.Integration.continuous_comp_upperHalfPlane_mk
    (ψT := ψT₂₄) (ψT' := ψT₂₄') (Dim24.b.continuous_ψT₂₄)
    (z := z) hz him (fun t => by simp [ψT₂₄', him t])

private lemma exists_bound_norm_hf_mul {z : ℝ → ℂ} (c : ℂ) (hz : Continuous z)
    (him : ∀ t : ℝ, 0 < (z t).im) :
    ∃ M, ∀ t ∈ (Ι (0 : ℝ) 1), ‖c * ψT₂₄' (z t)‖ ≤ M := by
  simpa using Integration.exists_bound_norm_uIoc_zero_one_of_continuous
    (f := fun t : ℝ => c * ψT₂₄' (z t))
    (continuous_const.mul (continuous_ψT₂₄'_comp (z := z) hz him))

/-- `ContDiff` for a function defined as `SmoothIntegralCommon.I` with `coeff t = (π * I) * z t`. -/
private theorem contDiff_of_eq_I0_mul {z : ℝ → ℂ} {c : ℂ} {f : ℝ → ℂ}
    (hfEq :
      ∀ x : ℝ,
        f x =
          MathlibExt.Geometry.SpherePacking.Integration.SmoothIntegralCommon.I
            (coeff := coeff z) (hf := fun t : ℝ ↦ c * ψT₂₄' (z t)) 0 x)
    (hz : Continuous z) (him : ∀ t : ℝ, 0 < (z t).im) (hnorm : ∀ t : ℝ, ‖z t‖ ≤ 2) :
    ContDiff ℝ (⊤ : ℕ∞) f := by
  simpa [funext hfEq] using
    (MathlibExt.Geometry.SpherePacking.Integration.SmoothIntegralCommon.contDiff_integral
      (coeff := coeff z) (hf := fun t : ℝ ↦ c * ψT₂₄' (z t))
      (continuous_const.mul (continuous_ψT₂₄'_comp (z := z) hz him))
      (continuous_const.mul hz)
      (exists_bound_norm_hf_mul (z := z) (c := c) hz him) (coeff_norm_le (z := z) hnorm))

/-- Polynomial decay bounds for iterated derivatives of `f`, assuming `im (z t) = 1`. -/
private theorem decay_of_eq_I0_of_coeff_re_mul {z : ℝ → ℂ} {c : ℂ} {f : ℝ → ℂ}
    (hfEq :
      ∀ x : ℝ,
        f x =
          MathlibExt.Geometry.SpherePacking.Integration.SmoothIntegralCommon.I
            (coeff := coeff z) (hf := fun t : ℝ ↦ c * ψT₂₄' (z t)) 0 x)
    (hz : Continuous z) (him : ∀ t : ℝ, 0 < (z t).im) (hnorm : ∀ t : ℝ, ‖z t‖ ≤ 2)
    (him1 : ∀ t : ℝ, (z t).im = 1) :
    ∀ (k n : ℕ), ∃ C, ∀ x : ℝ, 0 ≤ x → ‖x‖ ^ k * ‖iteratedFDeriv ℝ n f x‖ ≤ C := by
  simpa [funext hfEq] using
    (MathlibExt.Geometry.SpherePacking.Integration.SmoothIntegralCommon.decay_integral_of_coeff_re
      (coeff := coeff z) (hf := fun t : ℝ ↦ c * ψT₂₄' (z t))
      (continuous_const.mul (continuous_ψT₂₄'_comp (z := z) hz him))
      (continuous_const.mul hz)
      (exists_bound_norm_hf_mul (z := z) (c := c) hz him) (coeff_norm_le (z := z) hnorm)
      (coeff_re := fun t => by
        simp [coeff, Complex.mul_re, him1 t, mul_assoc]))

end MathlibExt.Geometry.SpherePacking.Dim24.b.Schwartz.SmoothJ24Common

namespace MathlibExt.Geometry.SpherePacking.Dim24.b.Schwartz.J2Smooth

open scoped Interval Manifold Topology UpperHalfPlane
open Complex Real Set MeasureTheory Filter intervalIntegral
  MathlibExt.Geometry.SpherePacking.MagicFunction.Parametrisations
  Dim24.b.RealIntegrals MathlibExt.RadialSchwartz

private lemma hfEq_J₂' (x : ℝ) :
    J₂' x = MathlibExt.Geometry.SpherePacking.Integration.SmoothIntegralCommon.I
      (coeff := MagicFunction.b.Schwartz.SmoothJ24Common.coeff z₂')
      (hf := fun t : ℝ ↦ (1 : ℂ) * ψT₂₄' (z₂' t)) 0 x := by
  simp [Integration.SmoothIntegralCommon.I, RealIntegrals.J₂',
    MagicFunction.b.Schwartz.SmoothJ24Common.coeff,
    MathlibExt.Geometry.SpherePacking.Integration.DifferentiationUnderIntegral.gN,
    Integration.DifferentiationUnderIntegral.g, mul_assoc, mul_left_comm, mul_comm]

/-- The contour piece `RealIntegrals.J₂'`,
$J_2'(u) = \int_0^1 \psi_T(-1 + t + i)\,e^{\pi i u (-1 + t + i)}\,dt$, is smooth ($C^\infty$) on
$\mathbb{R}$. -/
@[fun_prop] public theorem contDiff_J₂' : ContDiff ℝ (⊤ : ℕ∞) J₂' :=
  SmoothJ24Common.contDiff_of_eq_I0_mul (z := z₂') (c := (1 : ℂ)) hfEq_J₂'
    continuous_z₂' (fun t => by simp) norm_z₂'_le_two

/-- Schwartz decay of the contour piece $J_2'$ (`RealIntegrals.J₂'`) on $[0, \infty)$: for all
$k, n \in \mathbb{N}$ there is $C$ with $\lvert x\rvert^k \lVert D^n J_2'(x)\rVert \le C$ for every
real $x \ge 0$, where $D^n$ is the $n$-th iterated derivative. -/
public theorem decay_J₂' :
    ∀ (k n : ℕ), ∃ C, ∀ x : ℝ, 0 ≤ x → ‖x‖ ^ k * ‖iteratedFDeriv ℝ n J₂' x‖ ≤ C :=
  SmoothJ24Common.decay_of_eq_I0_of_coeff_re_mul (z := z₂') (c := (1 : ℂ)) hfEq_J₂'
    continuous_z₂' (fun t => by simp) norm_z₂'_le_two im_z₂'_eq_one

end MathlibExt.Geometry.SpherePacking.Dim24.b.Schwartz.J2Smooth

namespace MathlibExt.Geometry.SpherePacking.Dim24.b.Schwartz.J4Smooth

open scoped Interval Manifold Topology UpperHalfPlane
open Complex Real Set MeasureTheory Filter intervalIntegral
  MathlibExt.Geometry.SpherePacking.MagicFunction.Parametrisations
  Dim24.b.RealIntegrals MathlibExt.RadialSchwartz

private lemma hfEq_J₄' (x : ℝ) :
    J₄' x = MathlibExt.Geometry.SpherePacking.Integration.SmoothIntegralCommon.I
      (coeff := MagicFunction.b.Schwartz.SmoothJ24Common.coeff z₄')
      (hf := fun t : ℝ ↦ (-1 : ℂ) * ψT₂₄' (z₄' t)) 0 x := by
  simp [Integration.SmoothIntegralCommon.I, RealIntegrals.J₄',
    MagicFunction.b.Schwartz.SmoothJ24Common.coeff,
    MathlibExt.Geometry.SpherePacking.Integration.DifferentiationUnderIntegral.gN,
    Integration.DifferentiationUnderIntegral.g, mul_assoc, mul_left_comm, mul_comm]

/-- The contour piece `RealIntegrals.J₄'`,
$J_4'(u) = -\int_0^1 \psi_T(1 - t + i)\,e^{\pi i u (1 - t + i)}\,dt$, is smooth ($C^\infty$) on
$\mathbb{R}$. -/
@[fun_prop] public theorem contDiff_J₄' : ContDiff ℝ (⊤ : ℕ∞) J₄' :=
  SmoothJ24Common.contDiff_of_eq_I0_mul (z := z₄') (c := (-1 : ℂ)) hfEq_J₄'
    continuous_z₄' (fun t => by simp) norm_z₄'_le_two

/-- Schwartz decay of the contour piece $J_4'$ (`RealIntegrals.J₄'`) on $[0, \infty)$: for all
$k, n \in \mathbb{N}$ there is $C$ with $\lvert x\rvert^k \lVert D^n J_4'(x)\rVert \le C$ for every
real $x \ge 0$, where $D^n$ is the $n$-th iterated derivative. -/
public theorem decay_J₄' :
    ∀ (k n : ℕ), ∃ C, ∀ x : ℝ, 0 ≤ x → ‖x‖ ^ k * ‖iteratedFDeriv ℝ n J₄' x‖ ≤ C :=
  SmoothJ24Common.decay_of_eq_I0_of_coeff_re_mul (z := z₄') (c := (-1 : ℂ)) hfEq_J₄'
    continuous_z₄' (fun t => by simp) norm_z₄'_le_two im_z₄'_eq_one

end MathlibExt.Geometry.SpherePacking.Dim24.b.Schwartz.J4Smooth

namespace MathlibExt.Geometry.SpherePacking.Dim24.b.Schwartz.J3Smooth

open scoped Interval Manifold Topology UpperHalfPlane MatrixGroups ModularForm
open Complex Real Set intervalIntegral
open MathlibExt.Geometry.SpherePacking.MagicFunction.Parametrisations
  MathlibExt.Geometry.SpherePacking.Dim24.b.RealIntegrals
      MathlibExt.RadialSchwartz
open Matrix ModularGroup ModularForm

lemma J₃'_eq (x : ℝ) :
    J₃' x = (-1 / 2 : ℂ) * cexp ((π : ℂ) * Complex.I * (x : ℂ)) * J₅' x := by
  have hJ3 :
      J₃' x =
        (∫ t in (0 : ℝ)..1,
            (Complex.I : ℂ) * ψI₂₄' (z₅' t) * cexp (π * (Complex.I : ℂ) * x * (z₅' t))) *
          cexp (π * (Complex.I : ℂ) * x) := by
    calc
      J₃' x
          = ∫ t in (0 : ℝ)..1,
              (Complex.I : ℂ) * ψT₂₄' (z₃' t) * cexp (π * (Complex.I : ℂ) * x * (z₃' t)) := by
              simp [RealIntegrals.J₃']
      _ = ∫ t in (0 : ℝ)..1,
              (Complex.I : ℂ) * ψI₂₄' (z₅' t) * cexp (π * (Complex.I : ℂ) * x * (z₅' t)) *
                cexp (π * (Complex.I : ℂ) * x) := by
              refine intervalIntegral.integral_congr fun t ht => ?_
              have htIcc : t ∈ Icc (0 : ℝ) 1 := by
                simpa [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using ht
              have hψ := Dim24.b.PsiParamRelations.ψT₂₄'_z₃'_eq_ψI₂₄'_z₅' (t := t) htIcc
              have hcexp : cexp (π * (Complex.I : ℂ) * x * (z₃' t)) =
                  cexp (π * (Complex.I : ℂ) * x * (z₅' t)) *
                    cexp (π * (Complex.I : ℂ) * x) := by
                have hz : z₃' t = z₅' t + 1 := by
                  simp [z₃'_eq_of_mem htIcc, z₅'_eq_of_mem htIcc, add_comm]
                simp [hz, mul_add, mul_assoc, mul_left_comm, mul_comm, Complex.exp_add]
              grind only
      _ = (∫ t in (0 : ℝ)..1,
              (Complex.I : ℂ) * ψI₂₄' (z₅' t) * cexp (π * (Complex.I : ℂ) * x * (z₅' t))) *
            cexp (π * (Complex.I : ℂ) * x) := integral_mul_const _ _
  have hK :
      (∫ t in (0 : ℝ)..1,
          (Complex.I : ℂ) * ψI₂₄' (z₅' t) * cexp (π * (Complex.I : ℂ) * x * (z₅' t))) =
        (-1 / 2 : ℂ) * J₅' x := by
    set K : ℂ :=
      ∫ t in (0 : ℝ)..1, (Complex.I : ℂ) * ψI₂₄' (z₅' t) * cexp (π * (Complex.I : ℂ) * x * (z₅' t))
    have hJ5 : J₅' x = (-2 : ℂ) * K := by simp [RealIntegrals.J₅', K]
    grind only
  calc
    J₃' x = ((-1 / 2 : ℂ) * J₅' x) * cexp (π * (Complex.I : ℂ) * x) := by simpa [hK] using hJ3
    _ = (-1 / 2 : ℂ) * cexp ((π : ℂ) * Complex.I * (x : ℂ)) * J₅' x := by ring_nf

/-- The contour piece `RealIntegrals.J₃'`,
$J_3'(u) = \int_0^1 i\,\psi_T(1 + it)\,e^{\pi i u (1 + it)}\,dt$, is smooth ($C^\infty$) on
$\mathbb{R}$. -/
@[fun_prop] public theorem contDiff_J₃' : ContDiff ℝ (⊤ : ℕ∞) J₃' := by
  have hExp : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ ↦ cexp ((π : ℂ) * Complex.I * (x : ℂ))) :=
    ((contDiff_const.mul contDiff_const).mul ofRealCLM.contDiff).cexp
  have hmul : ContDiff ℝ (⊤ : ℕ∞)
      (fun x : ℝ ↦ (-1 / 2 : ℂ) * cexp ((π : ℂ) * Complex.I * (x : ℂ)) * J₅' x) :=
    (contDiff_const.mul hExp).mul Dim24.b.Schwartz.J5Smooth.contDiff_J₅'
  have hEq : (fun x : ℝ ↦ (-1 / 2 : ℂ) * cexp ((π : ℂ) * Complex.I * (x : ℂ)) * J₅' x) = J₃' :=
    funext fun x => by
      simpa [mul_assoc, mul_left_comm, mul_comm] using (J₃'_eq (x := x)).symm
  simpa [hEq] using hmul

/-- Schwartz decay of the contour piece $J_3'$ (`RealIntegrals.J₃'`) on $[0, \infty)$: for all
$k, n \in \mathbb{N}$ there is $C$ with $\lvert x\rvert^k \lVert D^n J_3'(x)\rVert \le C$ for every
real $x \ge 0$, where $D^n$ is the $n$-th iterated derivative. -/
public theorem decay_J₃' :
    ∀ (k n : ℕ), ∃ C, ∀ x : ℝ, 0 ≤ x → ‖x‖ ^ k * ‖iteratedFDeriv ℝ n J₃' x‖ ≤ C := fun k n => by
  let f : ℝ → ℂ := fun x ↦ (-1 / 2 : ℂ) • cexp ((x : ℂ) * ((Real.pi : ℂ) * Complex.I))
  have hf_cont : ContDiff ℝ (⊤ : ℕ∞) f := by
    simpa [f] using ((ofRealCLM.contDiff.mul contDiff_const).cexp.const_smul (-1 / 2 : ℂ))
  obtain ⟨C, hC⟩ := decay_iteratedFDeriv_mul_of_bound_left
    (f := f) (g := J₅') (k := k) (n := n) (B := fun m ↦ (1 / 2 : ℝ) * Real.pi ^ m)
    hf_cont Dim24.b.Schwartz.J5Smooth.contDiff_J₅'
    norm_iteratedFDeriv_smul_cexp_mul_pi_I_le
    (fun m => by simpa using (Dim24.b.Schwartz.J5Smooth.decay_J₅' (k := k) (n := m)))
  refine ⟨C, fun x hx => ?_⟩
  have hJ3fun : J₃' = fun y : ℝ ↦ f y * J₅' y :=
    funext fun y => by simp [f, mul_assoc, mul_left_comm, mul_comm, J₃'_eq (x := y)]
  simpa [hJ3fun] using hC x hx

end MathlibExt.Geometry.SpherePacking.Dim24.b.Schwartz.J3Smooth

namespace MathlibExt.Geometry.SpherePacking.Dim24.b.SchwartzIntegrals

open scoped ContDiff Topology
open MathlibExt.Geometry.SpherePacking.Dim24.b.RealIntegrals
open Set Complex Real SchwartzMap MathlibExt.RadialSchwartz

/-- The Schwartz function $r \mapsto c(r)\,J_1'(r)$ on $\mathbb{R}$, where $J_1'$ is the contour
piece `RealIntegrals.J₁'` and $c$ is the smooth cutoff `cutoffC`, equal to $0$ for $r \le -1/2$
and to $1$ for $r \ge 0$; so it agrees with $J_1'$ on $[0, \infty)$. -/
public def J₁' : 𝓢(ℝ, ℂ) := MathlibExt.RadialSchwartz.fCutSchwartz (f := RealIntegrals.J₁')
  Dim24.b.Schwartz.J1Smooth.contDiff_J₁' Dim24.b.Schwartz.J1Smooth.decay_J₁'
/-- The Schwartz function $r \mapsto c(r)\,J_2'(r)$ on $\mathbb{R}$, where $J_2'$ is the contour
piece `RealIntegrals.J₂'` and $c$ is the smooth cutoff `cutoffC`, equal to $0$ for $r \le -1/2$
and to $1$ for $r \ge 0$; so it agrees with $J_2'$ on $[0, \infty)$. -/
public def J₂' : 𝓢(ℝ, ℂ) := MathlibExt.RadialSchwartz.fCutSchwartz (f := RealIntegrals.J₂')
  Dim24.b.Schwartz.J2Smooth.contDiff_J₂' Dim24.b.Schwartz.J2Smooth.decay_J₂'
/-- The Schwartz function $r \mapsto c(r)\,J_3'(r)$ on $\mathbb{R}$, where $J_3'$ is the contour
piece `RealIntegrals.J₃'` and $c$ is the smooth cutoff `cutoffC`, equal to $0$ for $r \le -1/2$
and to $1$ for $r \ge 0$; so it agrees with $J_3'$ on $[0, \infty)$. -/
public def J₃' : 𝓢(ℝ, ℂ) := MathlibExt.RadialSchwartz.fCutSchwartz (f := RealIntegrals.J₃')
  Dim24.b.Schwartz.J3Smooth.contDiff_J₃' Dim24.b.Schwartz.J3Smooth.decay_J₃'
/-- The Schwartz function $r \mapsto c(r)\,J_4'(r)$ on $\mathbb{R}$, where $J_4'$ is the contour
piece `RealIntegrals.J₄'` and $c$ is the smooth cutoff `cutoffC`, equal to $0$ for $r \le -1/2$
and to $1$ for $r \ge 0$; so it agrees with $J_4'$ on $[0, \infty)$. -/
public def J₄' : 𝓢(ℝ, ℂ) := MathlibExt.RadialSchwartz.fCutSchwartz (f := RealIntegrals.J₄')
  Dim24.b.Schwartz.J4Smooth.contDiff_J₄' Dim24.b.Schwartz.J4Smooth.decay_J₄'
/-- The Schwartz function $r \mapsto c(r)\,J_5'(r)$ on $\mathbb{R}$, where $J_5'$ is the contour
piece `RealIntegrals.J₅'` and $c$ is the smooth cutoff `cutoffC`, equal to $0$ for $r \le -1/2$
and to $1$ for $r \ge 0$; so it agrees with $J_5'$ on $[0, \infty)$. -/
public def J₅' : 𝓢(ℝ, ℂ) := MathlibExt.RadialSchwartz.fCutSchwartz (f := RealIntegrals.J₅')
  Dim24.b.Schwartz.J5Smooth.contDiff_J₅' Dim24.b.Schwartz.J5Smooth.decay_J₅'

private theorem J₆'_smooth_aux :
    ContDiff ℝ ∞ (fun r ↦ MathlibExt.RadialSchwartz.cutoffC r * RealIntegrals.J₆' r) := by
  simpa using (MathlibExt.RadialSchwartz.contDiff_cutoffC_mul_of_contDiffOn_Ioi_neg1
    (f := RealIntegrals.J₆') Dim24.b.Schwartz.J6Smooth.contDiffOn_J₆'_Ioi_neg1)

/-- The Schwartz function $r \mapsto c(r)\,J_6'(r)$ on $\mathbb{R}$, where $J_6'$ is the contour
piece `RealIntegrals.J₆'` and $c$ is the smooth cutoff `cutoffC`, equal to $0$ for $r \le -1/2$
and to $1$ for $r \ge 0$; so it agrees with $J_6'$ on $[0, \infty)$. -/
public def J₆' : 𝓢(ℝ, ℂ) where
  toFun := MathlibExt.RadialSchwartz.fCut Dim24.b.RealIntegrals.J₆'
  smooth' := J₆'_smooth_aux
  decay' := by
    exact (MathlibExt.RadialSchwartz.cutoffC_mul_decay_of_nonneg_of_contDiff
      (f := Dim24.b.RealIntegrals.J₆') (hg_smooth := J₆'_smooth_aux)
      Dim24.b.Schwartz.J6Smooth.decay_J₆')

/-- The radial Schwartz function $x \mapsto J_1'(\lVert x\rVert^2)$ on $\mathbb{R}^{24}$, where
$J_1'$ is the Schwartz function `SchwartzIntegrals.J₁'` on $\mathbb{R}$. -/
@[expose] public def J₁ : 𝓢(EuclideanSpace ℝ (Fin 24), ℂ) :=
  schwartzMap_multidimensional_of_schwartzMap_real _ J₁'
/-- The radial Schwartz function $x \mapsto J_2'(\lVert x\rVert^2)$ on $\mathbb{R}^{24}$, where
$J_2'$ is the Schwartz function `SchwartzIntegrals.J₂'` on $\mathbb{R}$. -/
@[expose] public def J₂ : 𝓢(EuclideanSpace ℝ (Fin 24), ℂ) :=
  schwartzMap_multidimensional_of_schwartzMap_real _ J₂'
/-- The radial Schwartz function $x \mapsto J_3'(\lVert x\rVert^2)$ on $\mathbb{R}^{24}$, where
$J_3'$ is the Schwartz function `SchwartzIntegrals.J₃'` on $\mathbb{R}$. -/
@[expose] public def J₃ : 𝓢(EuclideanSpace ℝ (Fin 24), ℂ) :=
  schwartzMap_multidimensional_of_schwartzMap_real _ J₃'
/-- The radial Schwartz function $x \mapsto J_4'(\lVert x\rVert^2)$ on $\mathbb{R}^{24}$, where
$J_4'$ is the Schwartz function `SchwartzIntegrals.J₄'` on $\mathbb{R}$. -/
@[expose] public def J₄ : 𝓢(EuclideanSpace ℝ (Fin 24), ℂ) :=
  schwartzMap_multidimensional_of_schwartzMap_real _ J₄'
/-- The radial Schwartz function $x \mapsto J_5'(\lVert x\rVert^2)$ on $\mathbb{R}^{24}$, where
$J_5'$ is the Schwartz function `SchwartzIntegrals.J₅'` on $\mathbb{R}$. -/
@[expose] public def J₅ : 𝓢(EuclideanSpace ℝ (Fin 24), ℂ) :=
  schwartzMap_multidimensional_of_schwartzMap_real _ J₅'
/-- The radial Schwartz function $x \mapsto J_6'(\lVert x\rVert^2)$ on $\mathbb{R}^{24}$, where
$J_6'$ is the Schwartz function `SchwartzIntegrals.J₆'` on $\mathbb{R}$. -/
@[expose] public def J₆ : 𝓢(EuclideanSpace ℝ (Fin 24), ℂ) :=
  schwartzMap_multidimensional_of_schwartzMap_real _ J₆'

/-- For $r \ge 0$, the Schwartz function `SchwartzIntegrals.J₁'` takes at $r$ the value $J_1'(r)$
of the contour piece `RealIntegrals.J₁'`. -/
@[simp] public lemma J₁'_apply_of_nonneg (r : ℝ) (hr : 0 ≤ r) :
    (J₁' : ℝ → ℂ) r = RealIntegrals.J₁' r := fCut_apply_of_nonneg _ hr
/-- For $r \ge 0$, the Schwartz function `SchwartzIntegrals.J₂'` takes at $r$ the value $J_2'(r)$
of the contour piece `RealIntegrals.J₂'`. -/
@[simp] public lemma J₂'_apply_of_nonneg (r : ℝ) (hr : 0 ≤ r) :
    (J₂' : ℝ → ℂ) r = RealIntegrals.J₂' r := fCut_apply_of_nonneg _ hr
/-- For $r \ge 0$, the Schwartz function `SchwartzIntegrals.J₃'` takes at $r$ the value $J_3'(r)$
of the contour piece `RealIntegrals.J₃'`. -/
@[simp] public lemma J₃'_apply_of_nonneg (r : ℝ) (hr : 0 ≤ r) :
    (J₃' : ℝ → ℂ) r = RealIntegrals.J₃' r := fCut_apply_of_nonneg _ hr
/-- For $r \ge 0$, the Schwartz function `SchwartzIntegrals.J₄'` takes at $r$ the value $J_4'(r)$
of the contour piece `RealIntegrals.J₄'`. -/
@[simp] public lemma J₄'_apply_of_nonneg (r : ℝ) (hr : 0 ≤ r) :
    (J₄' : ℝ → ℂ) r = RealIntegrals.J₄' r := fCut_apply_of_nonneg _ hr
/-- For $r \ge 0$, the Schwartz function `SchwartzIntegrals.J₅'` takes at $r$ the value $J_5'(r)$
of the contour piece `RealIntegrals.J₅'`. -/
@[simp] public lemma J₅'_apply_of_nonneg (r : ℝ) (hr : 0 ≤ r) :
    (J₅' : ℝ → ℂ) r = RealIntegrals.J₅' r := fCut_apply_of_nonneg _ hr
/-- For $r \ge 0$, the Schwartz function `SchwartzIntegrals.J₆'` takes at $r$ the value $J_6'(r)$
of the contour piece `RealIntegrals.J₆'`. -/
@[simp] public lemma J₆'_apply_of_nonneg (r : ℝ) (hr : 0 ≤ r) :
    (J₆' : ℝ → ℂ) r = RealIntegrals.J₆' r := fCut_apply_of_nonneg _ hr

end MathlibExt.Geometry.SpherePacking.Dim24.b.SchwartzIntegrals
namespace MathlibExt.Geometry.SpherePacking.Dim24

open SchwartzMap MathlibExt.RadialSchwartz
  MathlibExt.Geometry.SpherePacking.Dim24.b.SchwartzIntegrals

/-- The radial profile of the $-1$ eigenfunction $b$ of [CKMRV, Lemma 3.1] as a Schwartz function
on $\mathbb{R}$: the sum $J_1' + J_2' + J_3' + J_4' + J_5' + J_6'$ of the Schwartz functions
`SchwartzIntegrals.J₁'`, …, `SchwartzIntegrals.J₆'`. -/
@[expose] public def b₂₄Radial : 𝓢(ℝ, ℂ) :=
  J₁' + J₂' + J₃' + J₄' + J₅' + J₆'

/-- The $-1$ Fourier eigenfunction $b$ of [CKMRV, Lemma 3.1] on $\mathbb{R}^{24}$, as the radial
Schwartz function $x \mapsto B(\lVert x\rVert^2)$, where $B$ is the Schwartz function `b₂₄Radial`
on $\mathbb{R}$. -/
@[expose] public def b₂₄ : 𝓢(EuclideanSpace ℝ (Fin 24), ℂ) :=
  schwartzMap_multidimensional_of_schwartzMap_real (EuclideanSpace ℝ (Fin 24)) b₂₄Radial

/-- For every $x \in \mathbb{R}^{24}$, $b(x) = b'(\lVert x\rVert^2)$, where $b$ is `b₂₄` and
$b' = J_1' + J_2' + J_3' + J_4' + J_5' + J_6'$ is the radial profile `b₂₄'`, the sum of the six
contour pieces `RealIntegrals.J₁'`, …, `RealIntegrals.J₆'`. -/
public theorem b₂₄_apply (x : EuclideanSpace ℝ (Fin 24)) :
    b₂₄ x = b.RealIntegrals.b₂₄' (‖x‖ ^ 2) := by
  simp [b₂₄, b₂₄Radial, b.RealIntegrals.b₂₄', sq_nonneg ‖x‖, add_assoc]

end MathlibExt.Geometry.SpherePacking.Dim24

end

/-! ## Special values for `b`, notably `b 0 = 0`. -/

namespace MathlibExt.Geometry.SpherePacking.Dim24.b.SpecialValuesProof

open scoped UpperHalfPlane Topology
open Set SchwartzMap Real Complex Filter UpperHalfPlane ModularForm
  MathlibExt.Geometry.SpherePacking.Dim24.b.RealIntegrals
  MathlibExt.Geometry.SpherePacking.MagicFunction.Parametrisations

local notation "ℝ²⁴" => EuclideanSpace ℝ (Fin 24)

lemma J₁'_J₃_eq_neg_J₅'_zero : J₁' (0 : ℝ) + J₃' 0 = -J₅' 0 := by
  have hI (z : ℝ → ℂ) (hz : ∀ t ∈ Icc (0 : ℝ) 1, ψT₂₄' (z t) = ψI₂₄' (z₅' t)) :
      (∫ t in (0 : ℝ)..1, (Complex.I : ℂ) * ψT₂₄' (z t)) =
        ∫ t in (0 : ℝ)..1, (Complex.I : ℂ) * ψI₂₄' (z₅' t) :=
    intervalIntegral.integral_congr fun t ht => by
      simp [hz t (by simpa [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using ht)]
  have hJ1 : J₁' (0 : ℝ) = ∫ t in (0 : ℝ)..1, (Complex.I : ℂ) * ψI₂₄' (z₅' t) := by
    simpa [J₁'] using hI z₁' fun t => Dim24.b.PsiParamRelations.ψT₂₄'_z₁'_eq_ψI₂₄'_z₅' (t := t)
  have hJ3 : J₃' (0 : ℝ) = ∫ t in (0 : ℝ)..1, (Complex.I : ℂ) * ψI₂₄' (z₅' t) := by
    simpa [J₃'] using hI z₃' fun t => Dim24.b.PsiParamRelations.ψT₂₄'_z₃'_eq_ψI₂₄'_z₅' (t := t)
  simp [hJ1, hJ3, show J₅' (0 : ℝ) = (-2 : ℂ) *
    ∫ t in (0 : ℝ)..1, (Complex.I : ℂ) * ψI₂₄' (z₅' t) by simp [J₅']]; ring

lemma ψT₂₄'_z₂'_eq_ψI₂₄'_add_one (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    ψT₂₄' (z₂' t) = ψI₂₄' ((t : ℂ) + Complex.I) := by
  have hz2 : 0 < (z₂' t).im := im_z₂'_pos (t := t) (by simpa using ht)
  simpa [ψT₂₄', ψI₂₄', hz2, show ((1 : ℝ) +ᵥ ⟨z₂' t, hz2⟩ : ℍ) = ⟨(t : ℂ) + Complex.I, by simp⟩ by
    ext1; simp [z₂'_eq_of_mem (t := t) ht, add_left_comm, add_comm]] using
    (show ψT₂₄ ⟨z₂' t, hz2⟩ = ψI₂₄ ((1 : ℝ) +ᵥ ⟨z₂' t, hz2⟩) by
      rw [← ψI₂₄_slash_T, modular_slash_T_apply])

lemma ψS₂₄'_add_one (t : ℝ) (ht : 0 < t) :
    ψS₂₄' ((1 : ℂ) + t * Complex.I) = -ψS₂₄' (t * Complex.I) := by
  have hz0 : 0 < (t * Complex.I).im := by simpa using ht
  have hz1 : 0 < ((1 : ℂ) + t * Complex.I).im := by simpa using ht
  let z0H : ℍ := ⟨t * Complex.I, hz0⟩
  simpa [ψS₂₄', hz0, hz1, ht, z0H, show ((1 : ℝ) +ᵥ z0H : ℍ) = ⟨(1 : ℂ) + t * Complex.I, hz1⟩ by
    ext1; simp [z0H, add_comm]] using show ψS₂₄ ((1 : ℝ) +ᵥ z0H) = -ψS₂₄ z0H by
      simpa [modular_slash_T_apply] using congrArg (fun F : ℍ → ℂ => F z0H) ψS₂₄_slash_T

lemma integrableOn_ψS₂₄'_vertical_left :
    MeasureTheory.IntegrableOn (fun t : ℝ => ψS₂₄' (t * Complex.I)) (Ioi (1 : ℝ))
      MeasureTheory.volume := by
  rcases Dim24.b.exists_bound_norm_ψS₂₄_resToImagAxis_exp_Ici_one with
    ⟨C0, hC0⟩
  let C : ℝ := max C0 0
  have hC : ∀ t : ℝ, 1 ≤ t → ‖ψS₂₄.resToImagAxis t‖ ≤ C * Real.exp (-Real.pi * t) :=
    fun t ht => (hC0 t ht).trans (by gcongr; exact le_max_left _ _)
  have hEq : ∀ t : ℝ, 0 < t → ψS₂₄' (t * Complex.I) = ψS₂₄.resToImagAxis t := fun t ht0 => by
    simp [ψS₂₄', Function.resToImagAxis, ht0, mul_comm]
  refine MeasureTheory.Integrable.mono' (μ := MeasureTheory.volume.restrict (Ioi (1 : ℝ)))
    (by simpa [mul_assoc] using
      ((exp_neg_integrableOn_Ioi (a := (1 : ℝ)) (b := Real.pi) Real.pi_pos).const_mul C))
    ((((Function.continuousOn_resToImagAxis_Ici_one_of (F := ψS₂₄)
          Dim24.b.continuous_ψS₂₄).mono Set.Ioi_subset_Ici_self).congr
        fun t ht => hEq t (lt_trans (by norm_num) ht)).aestronglyMeasurable measurableSet_Ioi) <|
    MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => by
      simpa [hEq t (lt_trans (by norm_num) ht)] using hC t ht.le

/-- `J₂'(0) + J₄'(0)` equals `∫₀¹ ψS₂₄'(t + i) dt` via the parametrisations `z₂'`, `z₄'`,
the reflection identity `J₄' = -∫₀¹ ψT₂₄'(t + i)`, and the additive relation
`ψI₂₄ = ψT₂₄ + ψS₂₄`. -/
private lemma J2'_add_J4'_zero_eq :
    J₂' (0 : ℝ) + J₄' 0 = ∫ t in (0 : ℝ)..1, ψS₂₄' ((t : ℂ) + Complex.I) := by
  have hJ2 : J₂' (0 : ℝ) = ∫ t in (0 : ℝ)..1, ψI₂₄' ((t : ℂ) + Complex.I) := by
    simp only [J₂']; exact intervalIntegral.integral_congr fun t ht => by
      simp [ψT₂₄'_z₂'_eq_ψI₂₄'_add_one (t := t)
        (by simpa [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using ht)]
  have hJ4 : J₄' (0 : ℝ) = -∫ t in (0 : ℝ)..1, ψT₂₄' ((t : ℂ) + Complex.I) := by
    rw [show J₄' (0 : ℝ) = ∫ t in (0 : ℝ)..1, (-1 : ℂ) * ψT₂₄' (z₄' t) by simp [J₄']]
    have hEq :
        (∫ t in (0 : ℝ)..1, (-1 : ℂ) * ψT₂₄' (z₄' t)) =
          ∫ t in (0 : ℝ)..1, (-1 : ℂ) * ψT₂₄' ((1 - t : ℂ) + Complex.I) :=
      intervalIntegral.integral_congr fun t ht => by
        have htIcc : t ∈ Icc (0 : ℝ) 1 := by
          simpa [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using ht
        simp [show z₄' t = (1 - (t : ℂ)) + Complex.I by simpa using z₄'_eq_of_mem htIcc]
    let f : ℝ → ℂ := fun u => ψT₂₄' ((u : ℂ) + Complex.I)
    rw [hEq]
    trans ((-1 : ℂ) * ∫ t in (0 : ℝ)..1, ψT₂₄' ((1 - t : ℂ) + Complex.I))
    · exact intervalIntegral.integral_const_mul (-1 : ℂ) _
    rw [(intervalIntegral.integral_congr fun t _ => by
          simp [f, show ((1 - t : ℝ) : ℂ) = (1 - t : ℂ) by push_cast; ring] :
            (∫ t in (0 : ℝ)..1, ψT₂₄' ((1 - t : ℂ) + Complex.I)) = ∫ t in (0 : ℝ)..1, f (1 - t)),
        (by simp : (∫ t in (0 : ℝ)..1, f (1 - t)) = ∫ t in (0 : ℝ)..1, f t), neg_one_mul]
  have hrel : ∀ t : ℝ, ψI₂₄' ((t : ℂ) + Complex.I) - ψT₂₄' ((t : ℂ) + Complex.I) =
      ψS₂₄' ((t : ℂ) + Complex.I) := fun t => by
    have hz : 0 < (((t : ℂ) + Complex.I).im) := by simp
    have h := congrFun ψI₂₄_eq_add ⟨(t : ℂ) + Complex.I, hz⟩
    simp only [Pi.add_apply] at h
    simp [ψI₂₄', ψT₂₄', ψS₂₄', h]
  have hAddI : Continuous fun t : ℝ => (⟨(t : ℂ) + Complex.I, by simp⟩ : ℍ) :=
    Continuous.upperHalfPlaneMk (by fun_prop) (fun _ => by simp)
  simpa [hJ2, hJ4, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
    (intervalIntegral.integral_sub (μ := MeasureTheory.volume) (a := 0) (b := 1)
      ((by simpa [ψI₂₄', Function.comp_def] using
          Dim24.b.continuous_ψI₂₄.comp hAddI :
            Continuous fun t : ℝ => ψI₂₄' ((t : ℂ) + Complex.I)).intervalIntegrable _ _)
      ((by simpa [ψT₂₄', Function.comp_def] using
          Dim24.b.continuous_ψT₂₄.comp hAddI :
            Continuous fun t : ℝ => ψT₂₄' ((t : ℂ) + Complex.I)).intervalIntegrable _ _)).symm.trans
      (intervalIntegral.integral_congr fun t _ => hrel t)

/-- `ψS₂₄ ∘ ofComplex` is holomorphic on the open upper half plane (where `ofComplex` is the
canonical lift). -/
private lemma differentiableOn_ψS₂₄_ofComplex :
    DifferentiableOn ℂ (fun z : ℂ => ψS₂₄ (UpperHalfPlane.ofComplex z)) {z : ℂ | 0 < z.im} :=
  (UpperHalfPlane.mdifferentiable_iff (f := ψS₂₄)).1 ψS₂₄_mdifferentiable

/-- `ψS₂₄'` is continuous on the closed strip `[0,1] × [1,∞)`. -/
private lemma continuousOn_ψS₂₄'_strip :
    ContinuousOn ψS₂₄' (Set.uIcc (0 : ℝ) 1 ×ℂ (Ici (1 : ℝ))) := by
  have hsubset : (Set.uIcc (0 : ℝ) 1 ×ℂ (Ici (1 : ℝ))) ⊆ {z : ℂ | 0 < z.im} := fun z hz =>
    lt_of_lt_of_le (by norm_num) (by simpa [mem_Ici] using hz.2 : (1 : ℝ) ≤ z.im)
  refine (differentiableOn_ψS₂₄_ofComplex.continuousOn.mono hsubset).congr fun z hz => ?_
  have hz' : 0 < z.im := hsubset hz
  simp [ψS₂₄', hz', UpperHalfPlane.ofComplex_apply_of_im_pos hz']

/-- `ψS₂₄'` is differentiable at every interior point of the strip `(0,1) × (1,∞)`. -/
private lemma differentiableAt_ψS₂₄'_strip :
    ∀ z ∈ ((Ioo (min (0 : ℝ) 1) (max (0 : ℝ) 1)) ×ℂ (Ioi (1 : ℝ))) \ (∅ : Set ℂ),
      DifferentiableAt ℂ ψS₂₄' z := fun z hz => by
  have hzpos : 0 < z.im := lt_trans (by norm_num)
    (by simpa [mem_Ioi] using hz.1.2 : (1 : ℝ) < z.im)
  refine ((differentiableOn_ψS₂₄_ofComplex z hzpos).differentiableAt
    (isOpen_upperHalfPlaneSet.mem_nhds hzpos)).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds hzpos] with w hw
  simp [ψS₂₄', hw, UpperHalfPlane.ofComplex_apply_of_im_pos hw]

open Complex MathlibExt.RadialSchwartz in
/-- The rectangle integral of `ψS₂₄'` over the strip `[0,1] × [1,∞)` vanishes (Cauchy). -/
private lemma integral_ψS₂₄'_rect_eq_zero :
    (∫ (x : ℝ) in (0 : ℝ)..1, ψS₂₄' (x + (1 : ℝ) * Complex.I)) +
        (Complex.I • ∫ (t : ℝ) in Ioi (1 : ℝ), ψS₂₄' ((1 : ℂ) + t * Complex.I)) -
          (Complex.I • ∫ (t : ℝ) in Ioi (1 : ℝ), ψS₂₄' ((0 : ℂ) + t * Complex.I)) = 0 := by
  simpa [min_eq_left (zero_le_one : (0 : ℝ) ≤ 1), max_eq_right (zero_le_one : (0 : ℝ) ≤ 1)] using
  (integral_boundary_open_rect_eq_zero_of_differentiable_on_off_countable_of_integrable_on
      (y := (1 : ℝ)) (f := ψS₂₄') (x₁ := (0 : ℝ)) (x₂ := (1 : ℝ)) continuousOn_ψS₂₄'_strip
      (s := (∅ : Set ℂ)) (by simp) differentiableAt_ψS₂₄'_strip
      (by simpa using integrableOn_ψS₂₄'_vertical_left)
      (by
        simpa [MeasureTheory.IntegrableOn] using (integrableOn_ψS₂₄'_vertical_left.neg).congr
          (MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => by
            simp [ψS₂₄'_add_one t (lt_trans (by norm_num) ht)] :
            (fun t : ℝ => -ψS₂₄' (t * Complex.I)) =ᵐ[MeasureTheory.volume.restrict (Ioi (1 : ℝ))]
              fun t : ℝ => ψS₂₄' ((1 : ℂ) + t * Complex.I))) (fun ε hε => by
        obtain ⟨M, hM⟩ := eventually_atImInfty.1 (show ∀ᶠ z in UpperHalfPlane.atImInfty,
          ‖ψS₂₄ z‖ < ε by simpa [dist_eq_norm] using
            (Metric.tendsto_nhds.1 Dim24.b.tendsto_ψS₂₄_atImInfty) ε hε)
        refine ⟨max M 1, fun z hz => ?_⟩
        have hzpos : 0 < z.im := lt_of_lt_of_le (by norm_num) hz
        simpa [ψS₂₄', hzpos] using hM ⟨z, hzpos⟩ ((le_max_left _ _).trans hz)))

/-- `J₆' 0 = -2 * I • ∫ ψS₂₄' (t I)` via parametrisation of `z₆'`. -/
private lemma J₆'_zero_eq :
    J₆' (0 : ℝ) =
      (-2 : ℂ) * (Complex.I • ∫ (t : ℝ) in Ioi (1 : ℝ), ψS₂₄' (t * Complex.I)) := by
  rw [show J₆' (0 : ℝ) = (-2 : ℂ) *
      ∫ t in Set.Ici (1 : ℝ), (Complex.I : ℂ) * ψS₂₄' (z₆' t) by simp [J₆'],
    MeasureTheory.integral_Ici_eq_integral_Ioi,
    MeasureTheory.integral_congr_ae (g := fun t : ℝ => (Complex.I : ℂ) * ψS₂₄' (t * Complex.I))
      (MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => by
        simp [z₆'_eq_of_mem (t := t)
          (le_of_lt (by simpa [Set.mem_Ioi] using ht)), mul_comm])]
  rw [smul_eq_mul, MeasureTheory.integral_const_mul]

lemma J₂'_J₄_eq_neg_J₆'_zero : J₂' (0 : ℝ) + J₄' 0 = -J₆' 0 := by
  have hright : (∫ (t : ℝ) in Ioi (1 : ℝ), ψS₂₄' ((1 : ℂ) + t * Complex.I)) =
      -∫ (t : ℝ) in Ioi (1 : ℝ), ψS₂₄' (t * Complex.I) := by
    simpa [MeasureTheory.integral_neg] using MeasureTheory.integral_congr_ae
      (g := fun t : ℝ => -ψS₂₄' (t * Complex.I))
      (MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => by
        simp [ψS₂₄'_add_one t (lt_trans (by norm_num) ht)])
  have hhor : (∫ (x : ℝ) in (0 : ℝ)..1, ψS₂₄' ((x : ℂ) + Complex.I)) -
      (2 : ℂ) * (Complex.I • ∫ (t : ℝ) in Ioi (1 : ℝ), ψS₂₄' (t * Complex.I)) = 0 := by
    simpa [two_mul, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, smul_neg]
      using show (∫ (x : ℝ) in (0 : ℝ)..1, ψS₂₄' (x + (1 : ℝ) * Complex.I)) +
        (Complex.I • (-∫ (t : ℝ) in Ioi (1 : ℝ), ψS₂₄' (t * Complex.I))) -
          (Complex.I • ∫ (t : ℝ) in Ioi (1 : ℝ), ψS₂₄' (t * Complex.I)) = 0 by
        simpa [hright] using integral_ψS₂₄'_rect_eq_zero
  exact J2'_add_J4'_zero_eq.trans (eq_neg_of_add_eq_zero_left (by
    simp [show (∫ (x : ℝ) in (0 : ℝ)..1, ψS₂₄' ((x : ℂ) + Complex.I)) =
        (2 : ℂ) * (Complex.I • ∫ (t : ℝ) in Ioi (1 : ℝ), ψS₂₄' (t * Complex.I)) by
      simpa [sub_eq_zero] using hhor, J₆'_zero_eq]))

/-- `b(0) = 0`: the six contour pieces cancel at `r = 0`. -/
private theorem b₂₄'_zero : Dim24.b.RealIntegrals.b₂₄' 0 = 0 := by
  rw [Dim24.b.RealIntegrals.b₂₄']
  linear_combination J₂'_J₄_eq_neg_J₆'_zero + J₁'_J₃_eq_neg_J₅'_zero

end MathlibExt.Geometry.SpherePacking.Dim24.b.SpecialValuesProof

namespace MathlibExt.Geometry.SpherePacking.Dim24

/-- The $-1$ eigenfunction $b$ (`b₂₄`) vanishes at the origin: $b(0) = 0$ [CKMRV, Section 3]. -/
public theorem b₂₄_zero : b₂₄ 0 = 0 := by
  rw [b₂₄_apply, norm_zero, zero_pow two_ne_zero]
  exact Dim24.b.SpecialValuesProof.b₂₄'_zero

end MathlibExt.Geometry.SpherePacking.Dim24
