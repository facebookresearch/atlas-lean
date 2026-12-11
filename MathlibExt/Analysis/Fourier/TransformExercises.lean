/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Two Fourier transform computations on the line

With the convention $\hat f(u)=\int e^{iux}f(x)\,dx$:

* the indicator of $[a,b]$ has transform $(e^{iub}-e^{iua})/(iu)$ for $u\ne0$ and $b-a$ at
  $u=0$; in particular the indicator of $[-n,n]$ has transform $2\sin(nu)/u$ for $u\ne0$;
* an integrable everywhere positive function satisfies $|\hat f(y)|<\hat f(0)$ for $y\ne0$,
  because $e^{iyx}$ cannot have constant phase on a set of positive measure.
-/

public section

open Complex MeasureTheory Set
open scoped ComplexConjugate

namespace FourierTransformExercises

/-- The transform of an indicator reduces to an interval integral. -/
private theorem integral_exp_indicator {a b : ℝ} (hab : a ≤ b) (u : ℝ) :
    ∫ x : ℝ, exp (u * x * I) * (Icc a b).indicator (fun _ ↦ (1 : ℂ)) x =
      ∫ x in a..b, exp (u * I * x) := by
  have : (fun x : ℝ ↦ exp (u * x * I) * (Icc a b).indicator (fun _ ↦ (1 : ℂ)) x) =
      (Icc a b).indicator fun x ↦ exp (u * I * x) := by
    funext x
    by_cases hx : x ∈ Icc a b
    · simp [hx, mul_right_comm]
    · simp [hx]
  rw [this, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hab]

/-- **Fourier transform of the indicator of a closed interval.** For real $a\le b$ and $u\ne0$,
$\int_{\mathbb R}e^{iux}\chi_{[a,b]}(x)\,dx=(e^{iub}-e^{iua})/(iu)$, and at $u=0$ the integral
is $b-a$.

Source: posed as an exercise in Richard F. Bass, *Real Analysis for Graduate Students*, version
5.0, Exercise 16.1, p. 169, https://bass.math.uconn.edu/, with the convention of (16.1), p. 161.
The formulas are derived here. -/
theorem fourier_indicator_Icc {a b : ℝ} (hab : a ≤ b) (u : ℝ) :
    (u ≠ 0 → ∫ x : ℝ, exp (u * x * I) * (Icc a b).indicator (fun _ ↦ (1 : ℂ)) x =
      (exp (u * b * I) - exp (u * a * I)) / (I * u)) ∧
    ∫ x : ℝ, exp ((0 : ℝ) * x * I) * (Icc a b).indicator (fun _ ↦ (1 : ℂ)) x = b - a := by
  refine ⟨fun hu ↦ ?_, ?_⟩
  · rw [integral_exp_indicator hab]
    have hc : (u : ℂ) * I ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr hu) I_ne_zero
    rw [integral_exp_mul_complex hc]
    congr 1
    · ring_nf
    · ring
  · rw [integral_exp_indicator hab]
    simp

/-- **Fourier transform of the indicator of a symmetric interval.** For $n\ge0$ and $u\ne0$,
$\int_{\mathbb R}e^{iux}\chi_{[-n,n]}(x)\,dx=2\sin(nu)/u$.

Source: posed as an exercise in Richard F. Bass, *Real Analysis for Graduate Students*, version
5.0, Exercise 16.1, p. 169, https://bass.math.uconn.edu/. The formula is derived here. -/
theorem fourier_indicator_Icc_neg {n : ℝ} (hn : 0 ≤ n) {u : ℝ} (hu : u ≠ 0) :
    ∫ x : ℝ, exp (u * x * I) * (Icc (-n) n).indicator (fun _ ↦ (1 : ℂ)) x =
      2 * Real.sin (n * u) / u := by
  rw [(fourier_indicator_Icc (by linarith) u).1 hu]
  have hu' : (u : ℂ) ≠ 0 := ofReal_ne_zero.mpr hu
  rw [div_eq_div_iff (mul_ne_zero I_ne_zero hu') hu']
  push_cast
  rw [Complex.sin]
  ring_nf
  rw [I_sq]
  ring_nf

/-- **The transform of a positive integrable function peaks only at the origin.** Let
$f:\mathbb R\to\mathbb R$ be integrable with $f(x)>0$ for every $x$, and let
$\hat f(y)=\int e^{iyx}f(x)\,dx$. Then $|\hat f(y)|<\hat f(0)=\int f$ for every $y\ne0$.

Source: posed as an exercise in Richard F. Bass, *Real Analysis for Graduate Students*, version
5.0, Exercise 16.3, p. 170, https://bass.math.uconn.edu/, stated here for functions on the
line; the hint on p. 446 rotates $\hat f(y)$ onto the positive axis and compares
$\int\cos(yx-\theta)f(x)\,dx$ with $\int f$. The almost-everywhere strictness argument and the
Lean proof are derived here. -/
theorem norm_fourier_lt_of_pos {f : ℝ → ℝ} (hf : Integrable f) (hpos : ∀ x, 0 < f x)
    {y : ℝ} (hy : y ≠ 0) : ‖∫ x : ℝ, exp (y * x * I) * f x‖ < ∫ x, f x := by
  set F : ℂ := ∫ x : ℝ, exp (y * x * I) * f x with hF
  have hfC : Integrable (fun x ↦ (f x : ℂ)) := hf.ofReal
  have hexp_meas : AEStronglyMeasurable (fun x : ℝ ↦ exp (y * x * I)) volume :=
    (by fun_prop : Continuous fun x : ℝ ↦ exp (y * x * I)).aestronglyMeasurable
  have hnorm_exp : ∀ x : ℝ, ‖exp (y * x * I)‖ = 1 := fun x ↦ by
    rw [show (y : ℂ) * x * I = ((y * x : ℝ) : ℂ) * I by push_cast; ring, norm_exp_ofReal_mul_I]
  have hint : Integrable fun x : ℝ ↦ exp (y * x * I) * f x :=
    hfC.bdd_mul hexp_meas (ae_of_all _ fun x ↦ (hnorm_exp x).le)
  have hfpos : 0 < ∫ x, f x := by
    rw [integral_pos_iff_support_of_nonneg (fun x ↦ (hpos x).le) hf]
    have : Function.support f = univ := eq_univ_of_forall fun x ↦ (hpos x).ne'
    rw [this, Real.volume_univ]; exact ENNReal.zero_lt_top
  rcases eq_or_ne F 0 with hF0 | hF0
  · rw [hF0, norm_zero]; exact hfpos
  -- rotate `F` onto the positive real axis
  set c : ℂ := conj F / ‖F‖ with hc
  have hFn : (‖F‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hF0)
  have hcF : c * F = ‖F‖ := by
    rw [hc, div_mul_eq_mul_div, mul_comm, mul_conj, normSq_eq_norm_sq, ofReal_pow, sq,
      mul_div_assoc, div_self hFn, mul_one]
  have hnc : ‖c‖ = 1 := by
    rw [hc, norm_div, norm_conj, norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr hF0)]
  set g : ℝ → ℝ := fun x ↦ re (c * exp (y * x * I)) with hg
  have hg_le : ∀ x, g x ≤ 1 := fun x ↦ (re_le_norm _).trans (by
    rw [norm_mul, hnc, hnorm_exp, one_mul])
  have hgint : Integrable fun x ↦ g x * f x := by
    refine hf.bdd_mul (c := 1) ?_ (ae_of_all _ fun x ↦ ?_)
    · exact (by fun_prop : Continuous g).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_le]
      exact ⟨by
        have := (abs_le.mp (abs_re_le_norm (c * exp (y * x * I)))).1
        rw [norm_mul, hnc, hnorm_exp, one_mul] at this; exact this, hg_le x⟩
  have hnormF : ‖F‖ = ∫ x, g x * f x := by
    have h1 : (‖F‖ : ℂ) = ∫ x : ℝ, c * (exp (y * x * I) * f x) := by
      rw [integral_const_mul, ← hF, hcF]
    have h2 := congrArg re h1
    rw [ofReal_re] at h2
    have h3 := integral_re (𝕜 := ℂ) (hint.const_mul c)
    simp only [RCLike.re_to_complex] at h3
    rw [h2, ← h3]
    congr 1; funext x
    simp only [hg, ← mul_assoc]
    rw [show c * exp (y * x * I) * (f x : ℂ) = (c * exp (y * x * I)) * ((f x : ℝ) : ℂ) from rfl,
      re_mul_ofReal]
  rw [hnormF]
  by_contra hge
  push Not at hge
  -- the nonnegative function `(1 - g) f` has integral zero, hence vanishes almost everywhere
  have hdiff : ∫ x, (1 - g x) * f x = 0 := by
    have : ∫ x, (1 - g x) * f x = (∫ x, f x) - ∫ x, g x * f x := by
      rw [← integral_sub hf hgint]; congr 1; funext x; ring
    rw [this]
    have := integral_mono hgint hf fun x ↦ by
      dsimp only; nlinarith [hg_le x, hpos x]
    linarith
  have hnn : 0 ≤ fun x ↦ (1 - g x) * f x := fun x ↦
    mul_nonneg (by linarith [hg_le x]) (hpos x).le
  have hint2 : Integrable fun x ↦ (1 - g x) * f x := by
    have := hf.sub hgint
    refine this.congr (ae_of_all _ fun x ↦ ?_)
    simp only [Pi.sub_apply]; ring
  have hae := (integral_eq_zero_iff_of_nonneg hnn hint2).mp hdiff
  -- so `c e^{iyx} = 1` almost everywhere, which confines `x` to a countable set
  have hS : ∀ᵐ x : ℝ ∂volume, c * exp (y * x * I) = 1 := hae.mono fun x hx ↦ by
    simp only [Pi.zero_apply] at hx
    have hg1 : g x = 1 := by
      have := mul_eq_zero.mp hx
      rcases this with h | h
      · linarith
      · exact absurd h (hpos x).ne'
    have hn : ‖c * exp (y * x * I)‖ = 1 := by rw [norm_mul, hnc, hnorm_exp, one_mul]
    apply Complex.ext
    · rw [one_re]; exact hg1
    · have hre : (c * exp (y * x * I)).re = 1 := hg1
      have h4 := Complex.sq_norm (c * exp (y * x * I))
      rw [hn, normSq_apply, hre] at h4
      rw [one_im]
      nlinarith [sq_nonneg (c * exp (y * x * I)).im]
  have hcount : {x : ℝ | c * exp (y * x * I) = 1}.Countable := by
    rcases eq_empty_or_nonempty {x : ℝ | c * exp (y * x * I) = 1} with he | ⟨x₀, hx₀⟩
    · rw [he]; exact countable_empty
    refine (countable_range fun k : ℤ ↦ x₀ + 2 * Real.pi * k / y).mono fun x hx ↦ ?_
    have hc0 : c ≠ 0 := fun h ↦ by simp [h] at hnc
    have heq : exp (y * x * I) = exp (y * x₀ * I) :=
      mul_left_cancel₀ hc0 ((show c * exp (y * x * I) = 1 from hx).trans hx₀.symm)
    obtain ⟨k, hk⟩ := exp_eq_exp_iff_exists_int.mp heq
    refine ⟨k, ?_⟩
    have hk' : ((y * x : ℝ) : ℂ) = ((y * x₀ + k * (2 * Real.pi) : ℝ) : ℂ) := by
      have := congrArg (fun z ↦ z / I) hk
      push_cast
      rw [mul_div_assoc, div_self I_ne_zero, mul_one, add_div,
        show (↑y * ↑x₀ * I) / I = ↑y * ↑x₀ by field_simp,
        show (↑k * (2 * ↑Real.pi * I)) / I = ↑k * (2 * ↑Real.pi) by field_simp] at this
      exact this
    have := ofReal_injective hk'
    field_simp
    linarith
  have hnull := hcount.measure_zero volume
  have h1 : volume {x : ℝ | ¬ c * exp (y * x * I) = 1} = 0 := ae_iff.mp hS
  have h2 : (univ : Set ℝ) ⊆ {x | c * exp (y * x * I) = 1} ∪ {x | ¬ c * exp (y * x * I) = 1} :=
    fun x _ ↦ em _
  have h3 := measure_mono_null h2 (measure_union_null hnull h1)
  rw [Real.volume_univ] at h3
  exact ENNReal.top_ne_zero h3

end FourierTransformExercises
