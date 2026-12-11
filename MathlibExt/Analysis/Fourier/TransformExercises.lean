/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# The Fourier transform of a positive function peaks only at the origin

With the convention $\hat f(u)=\int_{\mathbb R^n}e^{i\langle u,x\rangle}f(x)\,dx$, an
integrable everywhere positive function satisfies $|\hat f(y)|<\hat f(0)$ for $y\ne0$. After
rotating $\hat f(y)$ onto the positive axis, equality would force $e^{i\langle y,x\rangle}$ to
take one value almost everywhere; but it does so only on countably many parallel hyperplanes,
which form a null set.
-/

public section

open Complex MeasureTheory Set
open scoped ComplexConjugate

namespace FourierTransformExercises

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- A level set of `x ↦ ⟪y, x⟫` with `y ≠ 0` is a Lebesgue-null hyperplane. -/
private theorem volume_inner_eq {y : E} (hy : y ≠ 0) (t : ℝ) :
    volume {x : E | inner ℝ y x = t} = 0 := by
  have hyy : inner ℝ y y ≠ 0 := inner_self_ne_zero.mpr hy
  set p : E := (t / inner ℝ y y) • y with hp
  have hpt : inner ℝ y p = t := by
    rw [hp, inner_smul_right, div_mul_cancel₀ _ hyy]
  let s : AffineSubspace ℝ E := AffineSubspace.mk' p (LinearMap.ker (innerₛₗ ℝ y))
  have hsub : {x : E | inner ℝ y x = t} ⊆ s := fun x hx ↦ by
    rw [SetLike.mem_coe, AffineSubspace.mem_mk', LinearMap.mem_ker, innerₛₗ_apply_apply,
      vsub_eq_sub,
      inner_sub_right, hx, hpt, sub_self]
  have hne : s ≠ ⊤ := by
    intro htop
    have hmem : y +ᵥ p ∈ s := htop ▸ AffineSubspace.mem_top ℝ E _
    rw [AffineSubspace.mem_mk', vadd_vsub, LinearMap.mem_ker, innerₛₗ_apply_apply] at hmem
    exact hyy hmem
  exact measure_mono_null hsub (Measure.addHaar_affineSubspace volume s hne)

/-- **The transform of a positive integrable function peaks only at the origin.** Let
$f:\mathbb R^n\to\mathbb R$ be integrable with $f(x)>0$ for every $x$, and let
$\hat f(y)=\int e^{i\langle y,x\rangle}f(x)\,dx$. Then $|\hat f(y)|<\hat f(0)=\int f$ for every
$y\ne0$.

Source: posed as an exercise in Richard F. Bass, *Real Analysis for Graduate Students*, version
5.0, Exercise 16.3, p. 170, with the convention (16.1), p. 161, https://bass.math.uconn.edu/; the
hint on p. 446 rotates $\hat f(y)$ onto the positive axis and compares the real part with
$\int f$. The almost-everywhere strictness argument and the Lean proof are derived here. -/
theorem norm_fourier_lt_of_pos {f : E → ℝ} (hf : Integrable f) (hpos : ∀ x, 0 < f x)
    {y : E} (hy : y ≠ 0) : ‖∫ x : E, exp (inner ℝ y x * I) * f x‖ < ∫ x, f x := by
  set F : ℂ := ∫ x : E, exp (inner ℝ y x * I) * f x with hF
  have hfC : Integrable (fun x ↦ (f x : ℂ)) := hf.ofReal
  have hexp_meas : AEStronglyMeasurable (fun x : E ↦ exp (inner ℝ y x * I)) volume :=
    (by fun_prop : Continuous fun x : E ↦ exp (inner ℝ y x * I)).aestronglyMeasurable
  have hnorm_exp : ∀ x : E, ‖exp (inner ℝ y x * I)‖ = 1 := fun x ↦ by
    exact norm_exp_ofReal_mul_I _
  have hint : Integrable fun x : E ↦ exp (inner ℝ y x * I) * f x :=
    hfC.bdd_mul hexp_meas (ae_of_all _ fun x ↦ (hnorm_exp x).le)
  have hfpos : 0 < ∫ x, f x := by
    rw [integral_pos_iff_support_of_nonneg (fun x ↦ (hpos x).le) hf]
    have : Function.support f = univ := eq_univ_of_forall fun x ↦ (hpos x).ne'
    rw [this]; exact isOpen_univ.measure_pos volume univ_nonempty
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
  set g : E → ℝ := fun x ↦ re (c * exp (inner ℝ y x * I)) with hg
  have hg_le : ∀ x, g x ≤ 1 := fun x ↦ (re_le_norm _).trans (by
    rw [norm_mul, hnc, hnorm_exp, one_mul])
  have hgint : Integrable fun x ↦ g x * f x := by
    refine hf.bdd_mul (c := 1) ?_ (ae_of_all _ fun x ↦ ?_)
    · exact (by fun_prop : Continuous g).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_le]
      exact ⟨by
        have := (abs_le.mp (abs_re_le_norm (c * exp (inner ℝ y x * I)))).1
        rw [norm_mul, hnc, hnorm_exp, one_mul] at this; exact this, hg_le x⟩
  have hnormF : ‖F‖ = ∫ x, g x * f x := by
    have h1 : (‖F‖ : ℂ) = ∫ x : E, c * (exp (inner ℝ y x * I) * f x) := by
      rw [integral_const_mul, ← hF, hcF]
    have h2 := congrArg re h1
    rw [ofReal_re] at h2
    have h3 := integral_re (𝕜 := ℂ) (hint.const_mul c)
    simp only [RCLike.re_to_complex] at h3
    rw [h2, ← h3]
    congr 1; funext x
    simp only [hg, ← mul_assoc]
    rw [show c * exp (inner ℝ y x * I) * (f x : ℂ) =
        (c * exp (inner ℝ y x * I)) * ((f x : ℝ) : ℂ) from rfl, re_mul_ofReal]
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
  -- so `c e^{i⟨y,x⟩} = 1` almost everywhere, which confines `x` to a countable union of null
  -- hyperplanes
  have hS : ∀ᵐ x : E ∂volume, c * exp (inner ℝ y x * I) = 1 := hae.mono fun x hx ↦ by
    simp only [Pi.zero_apply] at hx
    have hg1 : g x = 1 := by
      have := mul_eq_zero.mp hx
      rcases this with h | h
      · linarith
      · exact absurd h (hpos x).ne'
    have hn : ‖c * exp (inner ℝ y x * I)‖ = 1 := by rw [norm_mul, hnc, hnorm_exp, one_mul]
    apply Complex.ext
    · rw [one_re]; exact hg1
    · have hre : (c * exp (inner ℝ y x * I)).re = 1 := hg1
      have h4 := Complex.sq_norm (c * exp (inner ℝ y x * I))
      rw [hn, normSq_apply, hre] at h4
      rw [one_im]
      nlinarith [sq_nonneg (c * exp (inner ℝ y x * I)).im]
  -- the set where `c e^{i⟨y,x⟩} = 1` lies in countably many parallel hyperplanes
  have hnull : volume {x : E | c * exp (inner ℝ y x * I) = 1} = 0 := by
    rcases eq_empty_or_nonempty {x : E | c * exp (inner ℝ y x * I) = 1} with he | ⟨x₀, hx₀⟩
    · rw [he]; exact measure_empty
    have hc0 : c ≠ 0 := fun h ↦ by simp [h] at hnc
    refine measure_mono_null
      (t := ⋃ k : ℤ, {x : E | inner ℝ y x = inner ℝ y x₀ + k * (2 * Real.pi)})
      (fun x hx ↦ ?_) (measure_iUnion_null fun k ↦ volume_inner_eq hy _)
    have heq : exp (inner ℝ y x * I) = exp (inner ℝ y x₀ * I) :=
      mul_left_cancel₀ hc0 ((show c * exp (inner ℝ y x * I) = 1 from hx).trans hx₀.symm)
    obtain ⟨k, hk⟩ := exp_eq_exp_iff_exists_int.mp heq
    refine mem_iUnion.mpr ⟨k, ?_⟩
    have hk' : ((inner ℝ y x : ℝ) : ℂ) = ((inner ℝ y x₀ + k * (2 * Real.pi) : ℝ) : ℂ) := by
      have := congrArg (fun z ↦ z / I) hk
      push_cast
      rw [mul_div_assoc, div_self I_ne_zero, mul_one, add_div,
        show (↑(inner ℝ y x₀) * I) / I = ↑(inner ℝ y x₀) by field_simp,
        show (↑k * (2 * ↑Real.pi * I)) / I = ↑k * (2 * ↑Real.pi) by field_simp] at this
      exact this
    exact ofReal_injective hk'
  have h1 : volume {x : E | ¬ c * exp (inner ℝ y x * I) = 1} = 0 := ae_iff.mp hS
  have h2 : (univ : Set E) ⊆
      {x | c * exp (inner ℝ y x * I) = 1} ∪ {x | ¬ c * exp (inner ℝ y x * I) = 1} :=
    fun x _ ↦ em _
  have h3 := measure_mono_null h2 (measure_union_null hnull h1)
  exact (isOpen_univ.measure_pos volume univ_nonempty).ne' h3

end FourierTransformExercises
