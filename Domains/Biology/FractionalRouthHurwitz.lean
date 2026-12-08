/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.CubicDiscriminant
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.FieldTheory.IsRealClosed.Real
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Algebra.Order.Polynomial
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue
import MathlibExt.Algebra.Polynomial.RouthHurwitzCubic

/-!
# Fractional Routh–Hurwitz conditions in low dimension

Stability conditions `|arg λ| > απ/2` for the roots of low-degree real
polynomials arising from fractional-order epidemic models.

`IsFractionallyStable` says every complex root satisfies the bound;
`fractional_routh_hurwitz_low_dim` gives, for `0 ≤ α < 1`, iff criteria in
degree 1, in degree 2, and for cubics with positive discriminant, the last via
`routhHurwitzCubic_iff`; two sufficient conditions for cubics with negative
discriminant, one from nonnegative coefficients with `a₃ > 0` for
`0 ≤ α < 2/3` via a real root and the quadratic cofactor, one from `a₁a₂ = a₃`
with `a₁, a₂ > 0` for `0 ≤ α < 1` via the factorization `(X + a₁)(X² + a₂)`;
a positive constant term is necessary for the fractional stability of a monic
`P` when `0 ≤ α < 1`.

## References

* E. Ahmed, A. S. Elgazzar, "On fractional order differential equations
  model for nonlocal epidemics", Physica A 379 (2007) 607–614, Section 2,
  Eqs. (2)–(8), Definition 1 and Proposition 1,
  https://doi.org/10.1016/j.physa.2007.01.010.
-/

@[expose] public section

namespace WantedExt.Biology.FractionalRouthHurwitzWanted

/-- Fractional-order stability of a real polynomial `P` at order `α`: every
complex root `z` of `P` satisfies `|arg z| > α * π / 2`, with Mathlib's convention
`Complex.arg 0 = 0`.

Source: E. Ahmed, A. S. Elgazzar, "On fractional order differential equations
model for nonlocal epidemics", Physica A 379 (2007) 607–614, Section 2, Eq. (2) for
all roots of Eq. (3). -/
def IsFractionallyStable (α : ℝ) (P : Polynomial ℝ) : Prop :=
  ∀ z : ℂ, Polynomial.aeval z P = 0 → |Complex.arg z| > α * Real.pi / 2

/-- A root with negative real part satisfies the fractional stability bound when `α < 1`. -/
private theorem arg_abs_gt_of_re_neg {z : ℂ} {α : ℝ} (hz : z.re < 0) (hα : α < 1) :
    |Complex.arg z| > α * Real.pi / 2 := by
  have h1 : Real.pi / 2 < |Complex.arg z| := by
    by_contra h
    push Not at h
    rw [Complex.abs_arg_le_pi_div_two_iff] at h
    linarith
  have hpi := Real.pi_pos
  have h2 : α * Real.pi < 1 * Real.pi := mul_lt_mul_of_pos_right hα hpi
  rw [one_mul] at h2
  linarith

/-- A nonzero purely imaginary root has `|arg| = π / 2`. -/
private theorem arg_abs_eq_of_re_zero {z : ℂ} (hre : z.re = 0) (him : z.im ≠ 0) :
    |Complex.arg z| = Real.pi / 2 := by
  rcases lt_or_gt_of_ne him with h | h
  · have haz : Complex.arg z = -(Real.pi / 2) :=
      Complex.arg_eq_neg_pi_div_two_iff.2 ⟨hre, h⟩
    rw [haz, abs_neg, abs_of_nonneg Real.pi_div_two_pos.le]
  · have haz : Complex.arg z = Real.pi / 2 :=
      Complex.arg_eq_pi_div_two_iff.2 ⟨hre, h⟩
    rw [haz, abs_of_nonneg Real.pi_div_two_pos.le]

/-- A real root of a fractionally stable polynomial at order `0 ≤ α` is negative. -/
private theorem re_neg_of_aeval {P : Polynomial ℝ} {α x : ℝ} (hα0 : 0 ≤ α)
    (hs : IsFractionallyStable α P) (hx : Polynomial.aeval (x : ℂ) P = 0) : x < 0 := by
  by_contra h
  push Not at h
  have harg : Complex.arg (x : ℂ) = 0 := Complex.arg_ofReal_of_nonneg h
  have h1 := hs (x : ℂ) hx
  rw [harg, abs_zero] at h1
  have hpi := Real.pi_pos
  have hnn : 0 ≤ α * Real.pi := mul_nonneg hα0 hpi.le
  linarith

private theorem aeval_linear_eq {z : ℂ} {a₁ : ℝ} :
    Polynomial.aeval z (Polynomial.X + Polynomial.C a₁) = z + (a₁ : ℂ) := by
  simp

private theorem aeval_quad_eq {z : ℂ} {a₁ a₂ : ℝ} :
    Polynomial.aeval z (Polynomial.X ^ 2 + Polynomial.C a₁ * Polynomial.X + Polynomial.C a₂) =
      z ^ 2 + (a₁ : ℂ) * z + (a₂ : ℂ) := by
  simp

private theorem aeval_cubic_eq {z : ℂ} {a₁ a₂ a₃ : ℝ} :
    Polynomial.aeval z (Polynomial.X ^ 3 + Polynomial.C a₁ * Polynomial.X ^ 2 +
      Polynomial.C a₂ * Polynomial.X + Polynomial.C a₃) =
      z ^ 3 + (a₁ : ℂ) * z ^ 2 + (a₂ : ℂ) * z + (a₃ : ℂ) := by
  simp

private theorem aeval_ofReal_of_eval_eq_zero {P : Polynomial ℝ} {r : ℝ} (h : P.eval r = 0) :
    Polynomial.aeval (r : ℂ) P = 0 := by
  rw [← Complex.coe_algebraMap, Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval, h,
    map_zero]

/-- Real and imaginary parts of a monic quadratic equation over `ℂ` with real coefficients. -/
private theorem quad_re_im {z : ℂ} {B C : ℝ}
    (h : z ^ 2 + (B : ℂ) * z + (C : ℂ) = 0) :
    z.re ^ 2 - z.im ^ 2 + B * z.re + C = 0 ∧ z.im * (2 * z.re + B) = 0 := by
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp [pow_two] at h1 h2
  constructor <;> linarith

/-- A non-real root of a real monic quadratic: twice the real part and the norm squared. -/
private theorem quad_nonreal {z : ℂ} {B C : ℝ}
    (h : z ^ 2 + (B : ℂ) * z + (C : ℂ) = 0) (him : z.im ≠ 0) :
    2 * z.re + B = 0 ∧ z.re ^ 2 + z.im ^ 2 = C := by
  obtain ⟨h1, h2⟩ := quad_re_im h
  have heq : 2 * z.re + B = 0 := (mul_eq_zero.1 h2).resolve_left him
  refine ⟨heq, ?_⟩
  have hB : B = -2 * z.re := by linarith
  rw [hB] at h1
  linear_combination -h1

/-- A real root `(-a₁ + s) / 2` for any `s` with `s ^ 2` equal to the discriminant, as an
evaluation. -/
private theorem quad_real_root_eval {a₁ a₂ r s : ℝ} (hs2 : s ^ 2 = a₁ ^ 2 - 4 * a₂)
    (hr : r = (-a₁ + s) / 2) :
    (Polynomial.X ^ 2 + Polynomial.C a₁ * Polynomial.X + Polynomial.C a₂).eval r = 0 := by
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C]
  rw [hr]
  linear_combination hs2 / 4

/-- A zero root contradicts fractional stability when `0 ≤ α`. -/
private theorem false_of_aeval_zero {P : Polynomial ℝ} {α : ℝ} (hα0 : 0 ≤ α)
    (hs : IsFractionallyStable α P) (hz : Polynomial.aeval (0 : ℂ) P = 0) : False := by
  have h1 := hs (0 : ℂ) hz
  rw [Complex.arg_zero, abs_zero] at h1
  have hpi := Real.pi_pos
  have hnn : 0 ≤ α * Real.pi := mul_nonneg hα0 hpi.le
  linarith

/-- Argument magnitude of a root in the unstable-focus case `a₁ < 0`, `a₁² < 4a₂`. -/
private theorem quad_pair_arg_abs {z : ℂ} {a₁ a₂ : ℝ} (ha₁ : a₁ < 0) (hd : a₁ ^ 2 < 4 * a₂)
    (h : z ^ 2 + (a₁ : ℂ) * z + (a₂ : ℂ) = 0) :
    |Complex.arg z| = |Real.arctan (Real.sqrt (4 * a₂ - a₁ ^ 2) / a₁)| := by
  have him : z.im ≠ 0 := by
    intro hcon
    obtain ⟨h1, -⟩ := quad_re_im h
    rw [hcon] at h1
    have hsq : (2 * z.re + a₁) ^ 2 = a₁ ^ 2 - 4 * a₂ := by linear_combination 4 * h1
    have hnn := sq_nonneg (2 * z.re + a₁)
    linarith
  obtain ⟨heq, hcs⟩ := quad_nonreal h him
  have hre : z.re = -a₁ / 2 := by linarith
  have hre_pos : 0 < z.re := by linarith
  have harglt : |Complex.arg z| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hre_pos)
  have hlo : -(Real.pi / 2) < Complex.arg z := (abs_lt.1 harglt).1
  have hhi : Complex.arg z < Real.pi / 2 := (abs_lt.1 harglt).2
  have htan : Complex.arg z = Real.arctan (z.im / z.re) := by
    have h := Real.arctan_tan hlo hhi
    rw [Complex.tan_arg] at h
    exact h.symm
  have hs2 : Real.sqrt (4 * a₂ - a₁ ^ 2) ^ 2 = 4 * a₂ - a₁ ^ 2 :=
    Real.sq_sqrt (by linarith)
  have hre2 : z.re ^ 2 = a₁ ^ 2 / 4 := by rw [hre]; ring
  have him2' : 4 * z.im ^ 2 = Real.sqrt (4 * a₂ - a₁ ^ 2) ^ 2 := by
    linear_combination 4 * hcs - 4 * hre2 - hs2
  have hsq4 : (Real.sqrt (4 * a₂ - a₁ ^ 2) / 2) ^ 2 =
      Real.sqrt (4 * a₂ - a₁ ^ 2) ^ 2 / 4 := by ring
  have him2 : z.im ^ 2 = (Real.sqrt (4 * a₂ - a₁ ^ 2) / 2) ^ 2 := by
    rw [hsq4]; linarith [him2']
  have ha₁ne : a₁ ≠ 0 := ne_of_lt ha₁
  have hden : (-a₁ / 2 : ℝ) ≠ 0 := by
    intro hcon
    apply ha₁ne
    linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 him2 with hcase | hcase
  · have hdiv : z.im / z.re = -(Real.sqrt (4 * a₂ - a₁ ^ 2) / a₁) := by
      rw [hcase, hre]
      field_simp
    rw [htan, hdiv, Real.arctan_neg, abs_neg]
  · have hdiv : z.im / z.re = Real.sqrt (4 * a₂ - a₁ ^ 2) / a₁ := by
      rw [hcase, hre]
      field_simp
    rw [htan, hdiv]

/-- The root `(-a₁ + s i) / 2` for any `s` with `s ^ 2 = 4a₂ - a₁²`, as an equation over `ℂ`. -/
private theorem quad_pair_root (a₁ a₂ s : ℝ) (hs2 : s ^ 2 = 4 * a₂ - a₁ ^ 2) :
    (⟨-a₁ / 2, s / 2⟩ : ℂ) ^ 2 + (a₁ : ℂ) * ⟨-a₁ / 2, s / 2⟩ + (a₂ : ℂ) = 0 := by
  apply Complex.ext <;> simp [pow_two] <;> linarith [hs2]

/-- Item 1: the linear case. -/
private theorem item1 (a₁ α : ℝ) (hα0 : 0 ≤ α) (hα1 : α < 1) :
    IsFractionallyStable α (Polynomial.X + Polynomial.C a₁) ↔ 0 < a₁ := by
  constructor
  · intro hs
    have hz0 : Polynomial.aeval ((-a₁ : ℝ) : ℂ) (Polynomial.X + Polynomial.C a₁) = 0 := by
      rw [aeval_linear_eq]
      push_cast
      ring
    have hneg := re_neg_of_aeval hα0 hs hz0
    linarith
  · intro ha₁ z hz
    rw [aeval_linear_eq] at hz
    have hz_eq : z = ((-a₁ : ℝ) : ℂ) := by
      have h1 : z = -((a₁ : ℝ) : ℂ) := by linear_combination hz
      rw [h1]
      simp
    have harg : Complex.arg z = Real.pi := by
      rw [hz_eq]
      exact Complex.arg_ofReal_of_neg (by linarith)
    rw [harg, abs_of_pos Real.pi_pos]
    have hpi := Real.pi_pos
    have h2 : α * Real.pi < 1 * Real.pi := mul_lt_mul_of_pos_right hα1 hpi
    rw [one_mul] at h2
    linarith

/-- Item 2: the quadratic case. -/
private theorem item2 (a₁ a₂ α : ℝ) (hα0 : 0 ≤ α) (hα1 : α < 1) :
    IsFractionallyStable α (Polynomial.X ^ 2 + Polynomial.C a₁ * Polynomial.X + Polynomial.C a₂) ↔
      ((0 < a₁ ∧ 0 < a₂) ∨ (a₁ = 0 ∧ 0 < a₂) ∨
        (a₁ < 0 ∧ a₁ ^ 2 < 4 * a₂ ∧
          |Real.arctan (Real.sqrt (4 * a₂ - a₁ ^ 2) / a₁)| > α * Real.pi / 2)) := by
  constructor
  · intro hs
    rcases lt_trichotomy a₁ 0 with hneg | heq | hpos
    · have hda : a₁ ^ 2 < 4 * a₂ := by
        by_contra hcon
        push Not at hcon
        have hD0 : 0 ≤ a₁ ^ 2 - 4 * a₂ := by linarith
        have hs2 : Real.sqrt (a₁ ^ 2 - 4 * a₂) ^ 2 = a₁ ^ 2 - 4 * a₂ :=
          Real.sq_sqrt hD0
        have hr_pos : 0 < (-a₁ + Real.sqrt (a₁ ^ 2 - 4 * a₂)) / 2 := by
          have hnn := Real.sqrt_nonneg (a₁ ^ 2 - 4 * a₂)
          linarith
        have heval := quad_real_root_eval (a₁ := a₁) (a₂ := a₂)
          (r := (-a₁ + Real.sqrt (a₁ ^ 2 - 4 * a₂)) / 2)
          (s := Real.sqrt (a₁ ^ 2 - 4 * a₂)) hs2 rfl
        have hae := aeval_ofReal_of_eval_eq_zero heval
        have hlt := re_neg_of_aeval hα0 hs hae
        linarith
      have hs2 : Real.sqrt (4 * a₂ - a₁ ^ 2) ^ 2 = 4 * a₂ - a₁ ^ 2 :=
        Real.sq_sqrt (by linarith)
      have hz0 := quad_pair_root a₁ a₂ _ hs2
      have hae0 : Polynomial.aeval (⟨-a₁ / 2, Real.sqrt (4 * a₂ - a₁ ^ 2) / 2⟩ : ℂ)
          (Polynomial.X ^ 2 + Polynomial.C a₁ * Polynomial.X + Polynomial.C a₂) = 0 := by
        rw [aeval_quad_eq]
        exact hz0
      have hstab0 := hs _ hae0
      rw [quad_pair_arg_abs hneg hda hz0] at hstab0
      exact Or.inr (Or.inr ⟨hneg, hda, hstab0⟩)
    · subst heq
      have ha₂ : 0 < a₂ := by
        by_contra hcon
        push Not at hcon
        rcases eq_or_lt_of_le hcon with heq2 | hlt2
        · have hz : Polynomial.aeval (0 : ℂ)
              (Polynomial.X ^ 2 + Polynomial.C 0 * Polynomial.X + Polynomial.C a₂) = 0 := by
            rw [aeval_quad_eq]
            simp [heq2]
          exact false_of_aeval_zero hα0 hs hz
        · have hr2 : Real.sqrt (-a₂) ^ 2 = -a₂ :=
            Real.sq_sqrt (by linarith)
          have hr_pos : 0 < Real.sqrt (-a₂) := Real.sqrt_pos.2 (by linarith)
          have heval : (Polynomial.X ^ 2 + Polynomial.C 0 * Polynomial.X +
              Polynomial.C a₂).eval (Real.sqrt (-a₂)) = 0 := by
            simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
              Polynomial.eval_X, Polynomial.eval_C]
            linear_combination hr2
          have hae := aeval_ofReal_of_eval_eq_zero heval
          have hlt := re_neg_of_aeval hα0 hs hae
          linarith
      exact Or.inr (Or.inl ⟨rfl, ha₂⟩)
    · have ha₂ : 0 < a₂ := by
        by_contra hcon
        push Not at hcon
        rcases eq_or_lt_of_le hcon with heq2 | hlt2
        · have hz : Polynomial.aeval (0 : ℂ)
              (Polynomial.X ^ 2 + Polynomial.C a₁ * Polynomial.X + Polynomial.C a₂) = 0 := by
            rw [aeval_quad_eq]
            simp [heq2]
          exact false_of_aeval_zero hα0 hs hz
        · have hsq := sq_nonneg a₁
          have hD0 : 0 ≤ a₁ ^ 2 - 4 * a₂ := by linarith
          have hs2 : Real.sqrt (a₁ ^ 2 - 4 * a₂) ^ 2 = a₁ ^ 2 - 4 * a₂ :=
            Real.sq_sqrt hD0
          have hsqrt : a₁ < Real.sqrt (a₁ ^ 2 - 4 * a₂) := by
            rw [Real.lt_sqrt hpos.le]
            linarith
          have hr_pos : 0 < (-a₁ + Real.sqrt (a₁ ^ 2 - 4 * a₂)) / 2 := by linarith
          have heval := quad_real_root_eval (a₁ := a₁) (a₂ := a₂)
            (r := (-a₁ + Real.sqrt (a₁ ^ 2 - 4 * a₂)) / 2)
            (s := Real.sqrt (a₁ ^ 2 - 4 * a₂)) hs2 rfl
          have hae := aeval_ofReal_of_eval_eq_zero heval
          have hlt := re_neg_of_aeval hα0 hs hae
          linarith
      exact Or.inl ⟨hpos, ha₂⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩)
    · have hH := (Polynomial.isHurwitz_monicQuadratic_iff a₁ a₂).2 ⟨h1, h2⟩
      intro z hz
      exact arg_abs_gt_of_re_neg (hH z hz) hα1
    · subst h1
      intro z hz
      rw [aeval_quad_eq] at hz
      obtain ⟨h1', h2'⟩ := quad_re_im hz
      have hre0 : z.re = 0 := by
        by_contra hcon
        rcases mul_eq_zero.1 h2' with him0 | hre0'
        · rw [him0] at h1'
          have hsq := sq_nonneg z.re
          linarith
        · have hrr : z.re = 0 := by linarith
          exact hcon hrr
      have him0 : z.im ≠ 0 := by
        intro hcon
        rw [hre0, hcon] at h1'
        linarith [h2]
      rw [arg_abs_eq_of_re_zero hre0 him0]
      have hpi := Real.pi_pos
      have h2'' : α * Real.pi < 1 * Real.pi := mul_lt_mul_of_pos_right hα1 hpi
      rw [one_mul] at h2''
      linarith
    · intro z hz
      rw [aeval_quad_eq] at hz
      rw [quad_pair_arg_abs h1 h2 hz]
      exact h3

/-- The cubic `toPoly` unfolds to our explicit polynomial. -/
private theorem cubic_toPoly_eq (a₁ a₂ a₃ : ℝ) :
    (⟨1, a₁, a₂, a₃⟩ : Cubic ℝ).toPoly =
      Polynomial.X ^ 3 + Polynomial.C a₁ * Polynomial.X ^ 2 +
        Polynomial.C a₂ * Polynomial.X + Polynomial.C a₃ := by
  simp [Cubic.toPoly]

/-- The explicit monic cubic has degree three. -/
private theorem cubic_natDegree (a₁ a₂ a₃ : ℝ) :
    (Polynomial.X ^ 3 + Polynomial.C a₁ * Polynomial.X ^ 2 +
      Polynomial.C a₂ * Polynomial.X + Polynomial.C a₃).natDegree = 3 := by
  rw [← cubic_toPoly_eq]
  exact Cubic.natDegree_of_a_ne_zero' one_ne_zero

/-- The explicit monic cubic is monic. -/
private theorem cubic_monic (a₁ a₂ a₃ : ℝ) :
    (Polynomial.X ^ 3 + Polynomial.C a₁ * Polynomial.X ^ 2 +
      Polynomial.C a₂ * Polynomial.X + Polynomial.C a₃).Monic := by
  rw [← cubic_toPoly_eq]
  exact Cubic.monic_of_a_eq_one'

/-- A monic real cubic factors at a real root, with explicit cofactor and coefficient relations. -/
private theorem cubic_factor (a₁ a₂ a₃ : ℝ) :
    ∃ (r B C₀ : ℝ),
      (Polynomial.X ^ 3 + Polynomial.C a₁ * Polynomial.X ^ 2 +
        Polynomial.C a₂ * Polynomial.X + Polynomial.C a₃) =
        (Polynomial.X - Polynomial.C r) *
          (Polynomial.X ^ 2 + Polynomial.C B * Polynomial.X + Polynomial.C C₀) ∧
      a₁ = B - r ∧ a₂ = C₀ - B * r ∧ a₃ = -r * C₀ ∧
      r ^ 3 + a₁ * r ^ 2 + a₂ * r + a₃ = 0 := by
  have hdeg := cubic_natDegree a₁ a₂ a₃
  have hmon := cubic_monic a₁ a₂ a₃
  obtain ⟨r, hr⟩ := IsRealClosed.exists_isRoot_of_odd_natDegree
    (f := Polynomial.X ^ 3 + Polynomial.C a₁ * Polynomial.X ^ 2 +
      Polynomial.C a₂ * Polynomial.X + Polynomial.C a₃) (by rw [hdeg]; decide)
  have heval : r ^ 3 + a₁ * r ^ 2 + a₂ * r + a₃ = 0 := by
    simpa [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C] using hr
  obtain ⟨Q, hQ⟩ := Polynomial.dvd_iff_isRoot.2 hr
  have hXne : Polynomial.X - Polynomial.C r ≠ 0 := Polynomial.X_sub_C_ne_zero r
  have hQne : Q ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hQ
    rw [hQ, Polynomial.natDegree_zero] at hdeg
    exact (by decide : (0 : ℕ) ≠ 3) hdeg
  have hQdeg : Q.natDegree = 2 := by
    have hmul := Polynomial.natDegree_mul hXne hQne
    rw [← hQ, hdeg, Polynomial.natDegree_X_sub_C] at hmul
    omega
  have hpq : ((Polynomial.X - Polynomial.C r) * Q).Monic := by
    rw [← hQ]
    exact hmon
  have hQm : Q.Monic := (Polynomial.monic_X_sub_C r).of_mul_monic_left hpq
  obtain ⟨B, C₀, hQ2⟩ : ∃ B C₀, Q = Polynomial.X ^ 2 + Polynomial.C B * Polynomial.X +
      Polynomial.C C₀ := by
    refine ⟨Q.coeff 1, Q.coeff 0, ?_⟩
    have hsum := Polynomial.as_sum_range_C_mul_X_pow' Q (n := 3) (by rw [hQdeg]; decide)
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_zero] at hsum
    have hc2 : Q.coeff 2 = 1 := by rw [← hQdeg]; exact hQm.coeff_natDegree
    rw [hc2] at hsum
    simp only [pow_zero, pow_one, mul_one, zero_add, Polynomial.C_1, one_mul] at hsum
    linear_combination hsum
  have hPQ : (Polynomial.X ^ 3 + Polynomial.C a₁ * Polynomial.X ^ 2 +
      Polynomial.C a₂ * Polynomial.X + Polynomial.C a₃) =
      (Polynomial.X - Polynomial.C r) *
        (Polynomial.X ^ 2 + Polynomial.C B * Polynomial.X + Polynomial.C C₀) := by
    rw [hQ, hQ2]
  have hQ0 : (Polynomial.X ^ 2 + Polynomial.C B * Polynomial.X +
      Polynomial.C C₀).coeff 0 = C₀ := by simp [Polynomial.coeff_X_pow]
  have hQ1 : (Polynomial.X ^ 2 + Polynomial.C B * Polynomial.X +
      Polynomial.C C₀).coeff 1 = B := by simp [Polynomial.coeff_X_pow]
  have hQ2c : (Polynomial.X ^ 2 + Polynomial.C B * Polynomial.X +
      Polynomial.C C₀).coeff 2 = 1 := by simp [Polynomial.coeff_X_pow]
  have hx2 : (Polynomial.X * (Polynomial.X ^ 2 + Polynomial.C B * Polynomial.X +
      Polynomial.C C₀)).coeff 2 =
      (Polynomial.X ^ 2 + Polynomial.C B * Polynomial.X + Polynomial.C C₀).coeff 1 :=
    Polynomial.coeff_X_mul _ 1
  have hx1 : (Polynomial.X * (Polynomial.X ^ 2 + Polynomial.C B * Polynomial.X +
      Polynomial.C C₀)).coeff 1 =
      (Polynomial.X ^ 2 + Polynomial.C B * Polynomial.X + Polynomial.C C₀).coeff 0 :=
    Polynomial.coeff_X_mul _ 0
  have hR2 : ((Polynomial.X - Polynomial.C r) *
      (Polynomial.X ^ 2 + Polynomial.C B * Polynomial.X + Polynomial.C C₀)).coeff 2
      = B - r := by
    rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul, hx2, hQ1, hQ2c]
    ring
  have hR1 : ((Polynomial.X - Polynomial.C r) *
      (Polynomial.X ^ 2 + Polynomial.C B * Polynomial.X + Polynomial.C C₀)).coeff 1
      = C₀ - B * r := by
    rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul, hx1, hQ0, hQ1]
    ring
  have hR0 : ((Polynomial.X - Polynomial.C r) *
      (Polynomial.X ^ 2 + Polynomial.C B * Polynomial.X + Polynomial.C C₀)).coeff 0
      = -r * C₀ := by
    rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul_zero, hQ0]
    ring
  have hL2 : (Polynomial.X ^ 3 + Polynomial.C a₁ * Polynomial.X ^ 2 +
      Polynomial.C a₂ * Polynomial.X + Polynomial.C a₃).coeff 2 = a₁ := by
    simp [Polynomial.coeff_X_pow]
  have hL1 : (Polynomial.X ^ 3 + Polynomial.C a₁ * Polynomial.X ^ 2 +
      Polynomial.C a₂ * Polynomial.X + Polynomial.C a₃).coeff 1 = a₂ := by
    simp [Polynomial.coeff_X_pow]
  have hL0 : (Polynomial.X ^ 3 + Polynomial.C a₁ * Polynomial.X ^ 2 +
      Polynomial.C a₂ * Polynomial.X + Polynomial.C a₃).coeff 0 = a₃ := by
    simp [Polynomial.coeff_X_pow]
  have e1 : a₁ = B - r := by
    have h2 := congrArg (fun p : Polynomial ℝ => p.coeff 2) hPQ
    rw [hL2, hR2] at h2
    exact h2
  have e2 : a₂ = C₀ - B * r := by
    have h1c := congrArg (fun p : Polynomial ℝ => p.coeff 1) hPQ
    rw [hL1, hR1] at h1c
    exact h1c
  have e3 : a₃ = -r * C₀ := by
    have h0c := congrArg (fun p : Polynomial ℝ => p.coeff 0) hPQ
    rw [hL0, hR0] at h0c
    exact h0c
  exact ⟨r, B, C₀, hPQ, e1, e2, e3, heval⟩

/-- The cubic discriminant factors through a real linear factor. -/
private theorem cubic_discr_eq {a₁ a₂ a₃ r B C₀ : ℝ}
    (e1 : a₁ = B - r) (e2 : a₂ = C₀ - B * r) (e3 : a₃ = -r * C₀) :
    (⟨1, a₁, a₂, a₃⟩ : Cubic ℝ).discr = (r ^ 2 + B * r + C₀) ^ 2 * (B ^ 2 - 4 * C₀) := by
  simp only [Cubic.discr]
  rw [e1, e2, e3]
  ring

/-- Item 3: the cubic case with positive discriminant. -/
private theorem item3 (a₁ a₂ a₃ α : ℝ) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hdisc : 0 < (⟨1, a₁, a₂, a₃⟩ : Cubic ℝ).discr) :
    IsFractionallyStable α (Polynomial.X ^ 3 + Polynomial.C a₁ * Polynomial.X ^ 2 +
      Polynomial.C a₂ * Polynomial.X + Polynomial.C a₃) ↔
      (0 < a₁ ∧ 0 < a₃ ∧ a₃ < a₁ * a₂) := by
  constructor
  · intro hs
    obtain ⟨r, B, C₀, hPQ, e1, e2, e3, -⟩ := cubic_factor a₁ a₂ a₃
    have hdisc2 : 0 < (r ^ 2 + B * r + C₀) ^ 2 * (B ^ 2 - 4 * C₀) := by
      rw [← cubic_discr_eq e1 e2 e3]
      exact hdisc
    have hquad : 0 < B ^ 2 - 4 * C₀ := by
      by_contra hcon
      push Not at hcon
      have hnn := sq_nonneg (r ^ 2 + B * r + C₀)
      have hle : (r ^ 2 + B * r + C₀) ^ 2 * (B ^ 2 - 4 * C₀) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hnn hcon
      linarith
    have hD0 : 0 ≤ B ^ 2 - 4 * C₀ := le_of_lt hquad
    set d := Real.sqrt (B ^ 2 - 4 * C₀) with hd_def
    have hds2 : d ^ 2 = B ^ 2 - 4 * C₀ := Real.sq_sqrt hD0
    have hexp : (Polynomial.X - Polynomial.C ((-B + d) / 2)) *
        (Polynomial.X - Polynomial.C ((-B - d) / 2)) =
        Polynomial.X ^ 2 + Polynomial.C B * Polynomial.X + Polynomial.C C₀ := by
      have h1 : (-B + d) / 2 + (-B - d) / 2 = -B := by ring
      have h2 : ((-B + d) / 2) * ((-B - d) / 2) = C₀ := by linear_combination -hds2 / 4
      have hexp0 : (Polynomial.X - Polynomial.C ((-B + d) / 2)) *
          (Polynomial.X - Polynomial.C ((-B - d) / 2)) =
          Polynomial.X ^ 2 +
            Polynomial.C (-(((-B + d) / 2) + ((-B - d) / 2))) * Polynomial.X +
            Polynomial.C (((-B + d) / 2) * ((-B - d) / 2)) := by
        simp only [map_add, map_neg, map_mul]
        ring
      rw [hexp0, h1, h2]
      simp
    have hmem : ∀ z : ℂ, Polynomial.aeval z
        (Polynomial.X ^ 3 + Polynomial.C a₁ * Polynomial.X ^ 2 +
          Polynomial.C a₂ * Polynomial.X + Polynomial.C a₃) = 0 →
        z = (r : ℂ) ∨ z = (((-B + d) / 2 : ℝ) : ℂ) ∨ z = (((-B - d) / 2 : ℝ) : ℂ) := by
      intro z hz
      have eXr : Polynomial.aeval z (Polynomial.X - Polynomial.C r) = z - (r : ℂ) := by simp
      have eQ : Polynomial.aeval z (Polynomial.X ^ 2 + Polynomial.C B * Polynomial.X +
          Polynomial.C C₀) = z ^ 2 + (B : ℂ) * z + (C₀ : ℂ) := aeval_quad_eq
      rw [hPQ, map_mul, eXr, eQ] at hz
      rcases mul_eq_zero.1 hz with hzr | hzQ
      · left
        have hz_eq : z = (r : ℂ) := by linear_combination hzr
        exact hz_eq
      · right
        have eQ2 : Polynomial.aeval z ((Polynomial.X - Polynomial.C ((-B + d) / 2)) *
            (Polynomial.X - Polynomial.C ((-B - d) / 2))) = 0 := by
          rw [hexp, eQ]
          exact hzQ
        have eXs : Polynomial.aeval z (Polynomial.X - Polynomial.C ((-B + d) / 2)) =
            z - (((-B + d) / 2 : ℝ) : ℂ) := by simp
        have eXt : Polynomial.aeval z (Polynomial.X - Polynomial.C ((-B - d) / 2)) =
            z - (((-B - d) / 2 : ℝ) : ℂ) := by simp
        rw [map_mul, eXs, eXt] at eQ2
        rcases mul_eq_zero.1 eQ2 with h1 | h1
        · left
          have hz_eq : z = (((-B + d) / 2 : ℝ) : ℂ) := by linear_combination h1
          exact hz_eq
        · right
          have hz_eq : z = (((-B - d) / 2 : ℝ) : ℂ) := by linear_combination h1
          exact hz_eq
    have hae_r : Polynomial.aeval (r : ℂ)
        (Polynomial.X ^ 3 + Polynomial.C a₁ * Polynomial.X ^ 2 +
          Polynomial.C a₂ * Polynomial.X + Polynomial.C a₃) = 0 := by
      rw [hPQ, map_mul]
      have e : Polynomial.aeval (r : ℂ) (Polynomial.X - Polynomial.C r) = 0 := by simp
      rw [e, zero_mul]
    have hae_s : Polynomial.aeval (((-B + d) / 2 : ℝ) : ℂ)
        (Polynomial.X ^ 3 + Polynomial.C a₁ * Polynomial.X ^ 2 +
          Polynomial.C a₂ * Polynomial.X + Polynomial.C a₃) = 0 := by
      have eQ0 : Polynomial.aeval (((-B + d) / 2 : ℝ) : ℂ)
          (Polynomial.X ^ 2 + Polynomial.C B * Polynomial.X + Polynomial.C C₀) = 0 := by
        have h1 : Polynomial.aeval (((-B + d) / 2 : ℝ) : ℂ)
            ((Polynomial.X - Polynomial.C ((-B + d) / 2)) *
              (Polynomial.X - Polynomial.C ((-B - d) / 2))) =
            Polynomial.aeval (((-B + d) / 2 : ℝ) : ℂ)
            (Polynomial.X ^ 2 + Polynomial.C B * Polynomial.X + Polynomial.C C₀) := by
          rw [hexp]
        rw [← h1, map_mul]
        have e : Polynomial.aeval (((-B + d) / 2 : ℝ) : ℂ)
            (Polynomial.X - Polynomial.C ((-B + d) / 2)) = 0 := by simp
        rw [e, zero_mul]
      rw [hPQ, map_mul, eQ0, mul_zero]
    have hae_t : Polynomial.aeval (((-B - d) / 2 : ℝ) : ℂ)
        (Polynomial.X ^ 3 + Polynomial.C a₁ * Polynomial.X ^ 2 +
          Polynomial.C a₂ * Polynomial.X + Polynomial.C a₃) = 0 := by
      have eQ0 : Polynomial.aeval (((-B - d) / 2 : ℝ) : ℂ)
          (Polynomial.X ^ 2 + Polynomial.C B * Polynomial.X + Polynomial.C C₀) = 0 := by
        have h1 : Polynomial.aeval (((-B - d) / 2 : ℝ) : ℂ)
            ((Polynomial.X - Polynomial.C ((-B + d) / 2)) *
              (Polynomial.X - Polynomial.C ((-B - d) / 2))) =
            Polynomial.aeval (((-B - d) / 2 : ℝ) : ℂ)
            (Polynomial.X ^ 2 + Polynomial.C B * Polynomial.X + Polynomial.C C₀) := by
          rw [hexp]
        rw [← h1, map_mul]
        have e : Polynomial.aeval (((-B - d) / 2 : ℝ) : ℂ)
            (Polynomial.X - Polynomial.C ((-B - d) / 2)) = 0 := by simp
        rw [e, mul_zero]
      rw [hPQ, map_mul, eQ0, mul_zero]
    have hr_neg : r < 0 := re_neg_of_aeval hα0 hs hae_r
    have hs_neg : (-B + d) / 2 < 0 := re_neg_of_aeval hα0 hs hae_s
    have ht_neg : (-B - d) / 2 < 0 := re_neg_of_aeval hα0 hs hae_t
    refine (MetaMathlibExt.routhHurwitzCubic_iff a₃ a₂ a₁).1 (fun z hz => ?_)
    have hae : Polynomial.aeval z
        (Polynomial.X ^ 3 + Polynomial.C a₁ * Polynomial.X ^ 2 +
          Polynomial.C a₂ * Polynomial.X + Polynomial.C a₃) = 0 := by
      rw [aeval_cubic_eq]
      exact hz
    rcases hmem z hae with rfl | rfl | rfl
    · simpa using hr_neg
    · simpa using hs_neg
    · simpa using ht_neg
  · intro hRH z hz
    obtain ⟨ha1, ha3, hlt⟩ := hRH
    have hneg := (MetaMathlibExt.routhHurwitzCubic_iff a₃ a₂ a₁).2 ⟨ha1, ha3, hlt⟩
    rw [aeval_cubic_eq] at hz
    exact arg_abs_gt_of_re_neg (hneg z hz) hα1

/-- Item 4: for `0 ≤ α < 2 / 3`, a monic cubic with negative discriminant,
`a₁ ≥ 0`, `a₂ ≥ 0` and `a₃ > 0` is fractionally stable. -/
private theorem item4 (a₁ a₂ a₃ α : ℝ) (_hα0 : 0 ≤ α) (hα23 : α < 2 / 3)
    (_hdisc : (⟨1, a₁, a₂, a₃⟩ : Cubic ℝ).discr < 0) (ha1 : 0 ≤ a₁) (ha2 : 0 ≤ a₂)
    (ha3 : 0 < a₃) :
    IsFractionallyStable α (Polynomial.X ^ 3 + Polynomial.C a₁ * Polynomial.X ^ 2 +
      Polynomial.C a₂ * Polynomial.X + Polynomial.C a₃) := by
  obtain ⟨r, B, C₀, hPQ, e1, e2, e3, heval_r⟩ := cubic_factor a₁ a₂ a₃
  have hr_neg : r < 0 := by
    by_contra hcon
    push Not at hcon
    have h_cube : 0 ≤ r ^ 2 * r := mul_nonneg (sq_nonneg r) hcon
    have h_a1 : 0 ≤ a₁ * r ^ 2 := mul_nonneg ha1 (sq_nonneg r)
    have h_a2 : 0 ≤ a₂ * r := mul_nonneg ha2 hcon
    linarith [heval_r, h_cube, h_a1, h_a2, ha3]
  have hC0 : 0 < C₀ := by
    have hpos : 0 < -r * C₀ := by rw [← e3]; exact ha3
    have hnegr : (0 : ℝ) < -r := by linarith
    exact pos_of_mul_pos_right hpos hnegr.le
  have eXr : ∀ z : ℂ, Polynomial.aeval z (Polynomial.X - Polynomial.C r) = z - (r : ℂ) :=
    fun z => by simp
  have eQ : ∀ z : ℂ, Polynomial.aeval z (Polynomial.X ^ 2 + Polynomial.C B * Polynomial.X +
      Polynomial.C C₀) = z ^ 2 + (B : ℂ) * z + (C₀ : ℂ) := fun z => aeval_quad_eq
  intro z hz
  rw [hPQ, map_mul, eXr, eQ] at hz
  rcases mul_eq_zero.1 hz with hzr | hzQ
  · have hz_eq : z = (r : ℂ) := by linear_combination hzr
    have harg : Complex.arg z = Real.pi := by
      rw [hz_eq]
      exact Complex.arg_ofReal_of_neg hr_neg
    rw [harg, abs_of_pos Real.pi_pos]
    have hpi := Real.pi_pos
    have h2 : α * Real.pi < 2 * Real.pi := by
      have h3 : α < 2 := by linarith [hα23]
      exact mul_lt_mul_of_pos_right h3 hpi
    linarith
  · by_cases him : z.im = 0
    · have hz_eq : z = ((z.re : ℝ) : ℂ) := by simp [Complex.ext_iff, him]
      have heval : (Polynomial.X ^ 3 + Polynomial.C a₁ * Polynomial.X ^ 2 +
          Polynomial.C a₂ * Polynomial.X + Polynomial.C a₃).eval z.re = 0 := by
        have hQeval : (Polynomial.X ^ 2 + Polynomial.C B * Polynomial.X +
            Polynomial.C C₀).eval z.re = 0 := by
          have hcast : (((z.re ^ 2 + B * z.re + C₀ : ℝ)) : ℂ) = 0 := by
            rw [hz_eq] at hzQ
            exact_mod_cast hzQ
          have hreal : z.re ^ 2 + B * z.re + C₀ = 0 := Complex.ofReal_eq_zero.1 hcast
          simpa [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
            Polynomial.eval_C] using hreal
        have hPe : (Polynomial.X ^ 3 + Polynomial.C a₁ * Polynomial.X ^ 2 +
            Polynomial.C a₂ * Polynomial.X + Polynomial.C a₃).eval z.re =
            (z.re - r) * (Polynomial.X ^ 2 + Polynomial.C B * Polynomial.X +
              Polynomial.C C₀).eval z.re := by
          rw [hPQ]
          simp [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
        rw [hPe, hQeval, mul_zero]
      have heq : z.re ^ 3 + a₁ * z.re ^ 2 + a₂ * z.re + a₃ = 0 := by
        simpa [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_C] using heval
      have hre_neg : z.re < 0 := by
        by_contra hcon
        push Not at hcon
        have h_cube : 0 ≤ z.re ^ 2 * z.re := mul_nonneg (sq_nonneg _) hcon
        have h_a1 : 0 ≤ a₁ * z.re ^ 2 := mul_nonneg ha1 (sq_nonneg _)
        have h_a2 : 0 ≤ a₂ * z.re := mul_nonneg ha2 hcon
        linarith [heq, h_cube, h_a1, h_a2, ha3]
      have harg : Complex.arg z = Real.pi := by
        rw [hz_eq]
        exact Complex.arg_ofReal_of_neg hre_neg
      rw [harg, abs_of_pos Real.pi_pos]
      have hpi := Real.pi_pos
      have h2 : α * Real.pi < 2 * Real.pi := by
        have h3 : α < 2 := by linarith [hα23]
        exact mul_lt_mul_of_pos_right h3 hpi
      linarith
    · obtain ⟨heq, hcs⟩ := quad_nonreal hzQ him
      have hα1 : α < 1 := by linarith [hα23]
      by_cases hre_le : z.re ≤ 0
      · rcases eq_or_lt_of_le hre_le with hre0 | hreneg
        · rw [arg_abs_eq_of_re_zero hre0 him]
          have hpi := Real.pi_pos
          have h2 : α * Real.pi < 1 * Real.pi := mul_lt_mul_of_pos_right hα1 hpi
          rw [one_mul] at h2
          linarith
        · exact arg_abs_gt_of_re_neg hreneg hα1
      · push Not at hre_le
        have hB : B = -2 * z.re := by linarith [heq]
        have hnegr : 2 * z.re ≤ -r := by
          have ha1e : a₁ = -2 * z.re - r := by linarith [e1, hB]
          linarith [ha1, ha1e]
        have hC0ge : 4 * z.re ^ 2 ≤ C₀ := by
          have hC0e : C₀ = a₂ + B * r := by linarith [e2]
          rw [hB] at hC0e
          have hprod : 0 ≤ (-r - 2 * z.re) * z.re :=
            mul_nonneg (by linarith [hnegr]) hre_le.le
          linarith [hC0e, ha2, hprod]
        have him_ge : 3 * z.re ^ 2 ≤ z.im ^ 2 := by linarith [hcs, hC0ge]
        have hre2pos : 0 < z.re ^ 2 := pow_pos hre_le 2
        have h1 : (3 : ℝ) ≤ (|z.im| / z.re) ^ 2 := by
          have hsq : |z.im| ^ 2 = z.im ^ 2 := by rw [pow_two, pow_two, abs_mul_abs_self]
          rw [div_pow, hsq, le_div_iff₀ hre2pos]
          exact him_ge
        have h2 : 0 ≤ |z.im| / z.re := div_nonneg (abs_nonneg _) hre_le.le
        have hratio : Real.sqrt 3 ≤ |z.im| / z.re := by
          have hle := Real.sqrt_le_sqrt h1
          rw [Real.sqrt_sq_eq_abs] at hle
          rw [abs_of_nonneg h2] at hle
          exact hle
        have harg_eq : |Complex.arg z| = Real.arctan (|z.im| / z.re) := by
          have hlt : |Complex.arg z| < Real.pi / 2 :=
            Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hre_le)
          have hlo : -(Real.pi / 2) < Complex.arg z := (abs_lt.1 hlt).1
          have hhi : Complex.arg z < Real.pi / 2 := (abs_lt.1 hlt).2
          have htan : Complex.arg z = Real.arctan (z.im / z.re) := by
            have h := Real.arctan_tan hlo hhi
            rw [Complex.tan_arg] at h
            exact h.symm
          have hodd : ∀ u : ℝ, |Real.arctan u| = Real.arctan |u| := by
            intro u
            rcases lt_or_ge u 0 with h | h
            · rw [abs_of_neg h]
              have h0 : Real.arctan 0 = 0 := Real.arctan_zero
              have hneg : Real.arctan u < 0 := by
                rw [← h0]
                exact Real.arctan_strictMono h
              rw [abs_of_neg hneg, Real.arctan_neg]
            · rw [abs_of_nonneg h]
              have h0 : Real.arctan 0 = 0 := Real.arctan_zero
              have hnn : 0 ≤ Real.arctan u := by
                rw [← h0]
                exact Real.arctan_mono h
              rw [abs_of_nonneg hnn]
          rw [htan, hodd]
          congr 1
          rw [abs_div, abs_of_pos hre_le]
        have hge : Real.pi / 3 ≤ Real.arctan (|z.im| / z.re) := by
          have h1' : Real.arctan (Real.sqrt 3) ≤ Real.arctan (|z.im| / z.re) :=
            Real.arctan_mono hratio
          rw [Real.arctan_sqrt_three] at h1'
          exact h1'
        rw [harg_eq]
        have hpi := Real.pi_pos
        have hlt : α * Real.pi / 2 < Real.pi / 3 := by
          have h1' : α * Real.pi < (2 / 3) * Real.pi :=
            mul_lt_mul_of_pos_right hα23 hpi
          linarith
        linarith [hge, hlt]

/-- Item 5: for `0 ≤ α < 1`, a monic cubic with negative discriminant,
`a₁ > 0`, `a₂ > 0` and `a₁ * a₂ = a₃` is fractionally stable, by the
factorization `(X + a₁)(X² + a₂)`. -/
private theorem item5 (a₁ a₂ a₃ : ℝ) (_hdisc : (⟨1, a₁, a₂, a₃⟩ : Cubic ℝ).discr < 0)
    (ha1 : 0 < a₁) (ha2 : 0 < a₂) (heq : a₁ * a₂ = a₃) (α : ℝ) (_hα0 : 0 ≤ α)
    (hα1 : α < 1) :
    IsFractionallyStable α (Polynomial.X ^ 3 + Polynomial.C a₁ * Polynomial.X ^ 2 +
      Polynomial.C a₂ * Polynomial.X + Polynomial.C a₃) := by
  have hfac : (Polynomial.X ^ 3 + Polynomial.C a₁ * Polynomial.X ^ 2 +
      Polynomial.C a₂ * Polynomial.X + Polynomial.C a₃) =
      (Polynomial.X + Polynomial.C a₁) *
        (Polynomial.X ^ 2 + Polynomial.C a₂) := by
    rw [← heq, Polynomial.C_mul]
    ring
  intro z hz
  rw [hfac, map_mul] at hz
  have e1 : Polynomial.aeval z (Polynomial.X + Polynomial.C a₁) = z + (a₁ : ℂ) :=
    aeval_linear_eq
  have e2 : Polynomial.aeval z (Polynomial.X ^ 2 + Polynomial.C a₂) = z ^ 2 + (a₂ : ℂ) := by
    simp
  rw [e1, e2] at hz
  rcases mul_eq_zero.1 hz with hlin | hquad
  · have hz_eq : z = ((-a₁ : ℝ) : ℂ) := by
      have h1 : z = -((a₁ : ℝ) : ℂ) := by linear_combination hlin
      rw [h1]
      simp
    have harg : Complex.arg z = Real.pi := by
      rw [hz_eq]
      exact Complex.arg_ofReal_of_neg (by linarith)
    rw [harg, abs_of_pos Real.pi_pos]
    have hpi := Real.pi_pos
    have h2 : α * Real.pi < 1 * Real.pi := mul_lt_mul_of_pos_right hα1 hpi
    rw [one_mul] at h2
    linarith
  · have h' : z ^ 2 + ((0 : ℝ) : ℂ) * z + (a₂ : ℂ) = 0 := by simpa using hquad
    obtain ⟨h1', h2'⟩ := quad_re_im h'
    have hre0 : z.re = 0 := by
      by_contra hcon
      rcases mul_eq_zero.1 h2' with him0 | hre0'
      · rw [him0] at h1'
        have hsq := sq_nonneg z.re
        linarith
      · have hrr : z.re = 0 := by linarith
        exact hcon hrr
    have him0 : z.im ≠ 0 := by
      intro hcon
      rw [hre0, hcon] at h1'
      linarith [ha2]
    rw [arg_abs_eq_of_re_zero hre0 him0]
    have hpi := Real.pi_pos
    have h2'' : α * Real.pi < 1 * Real.pi := mul_lt_mul_of_pos_right hα1 hpi
    rw [one_mul] at h2''
    linarith

/-- Item 6: at order `0 ≤ α`, the constant term of a monic stable polynomial is positive. -/
private theorem item6 (P : Polynomial ℝ) (α : ℝ) (hα0 : 0 ≤ α) (_hα1 : α < 1)
    (hP : P.Monic) (hs : IsFractionallyStable α P) : 0 < P.coeff 0 := by
  by_contra hcon
  push Not at hcon
  have hcoeff : P.eval 0 = P.coeff 0 := (Polynomial.coeff_zero_eq_eval_zero P).symm
  have hlc : P.leadingCoeff = 1 := hP
  rcases eq_or_lt_of_le hcon with heq | hlt
  · have heval0 : P.eval 0 = 0 := by rw [hcoeff, heq]
    obtain ⟨Q, hQ⟩ := Polynomial.dvd_iff_isRoot.2 heval0
    have hz : Polynomial.aeval (0 : ℂ) P = 0 := by
      rw [hQ]
      simp
    exact false_of_aeval_zero hα0 hs hz
  · have heval0 : P.eval 0 < 0 := by rw [hcoeff]; exact hlt
    by_cases hdeg : P.natDegree = 0
    · have hC : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg
      rw [hC, Polynomial.leadingCoeff_C] at hlc
      linarith [hlt]
    · have hdegpos : 0 < P.degree :=
        Polynomial.natDegree_pos_iff_degree_pos.1 (Nat.pos_of_ne_zero hdeg)
      have hnn : 0 ≤ P.leadingCoeff := by rw [hlc]; exact zero_le_one
      have htend := Polynomial.tendsto_atTop_of_leadingCoeff_nonneg hdegpos hnn
      have hex : ∃ x : ℝ, 0 < P.eval x ∧ 0 < x := by
        have e1 := htend.eventually_gt_atTop (0 : ℝ)
        have e2 : ∀ᶠ x : ℝ in Filter.atTop, (0 : ℝ) < x := Filter.eventually_gt_atTop 0
        exact (e1.and e2).exists
      obtain ⟨x, hxP, hxx⟩ := hex
      have hcont : ContinuousOn P.eval (Set.Icc 0 x) :=
        (Polynomial.continuous P).continuousOn
      have hmem : (0 : ℝ) ∈ Set.Ioo (P.eval 0) (P.eval x) := ⟨heval0, hxP⟩
      have hsub := intermediate_value_Ioo (a := 0) (b := x) hxx.le hcont
      obtain ⟨c, hcmem, hceq⟩ := hsub hmem
      have hcpos : 0 < c := hcmem.1
      have hae := aeval_ofReal_of_eval_eq_zero hceq
      have hlt_c := re_neg_of_aeval hα0 hs hae
      linarith

/-- **Fractional Routh–Hurwitz conditions in low dimension.** Let `α ∈ [0, 1)`
and let `P(λ) = λⁿ + a₁λⁿ⁻¹ + ⋯ + aₙ` have real coefficients. All roots of `P`
satisfy `|arg λ| > απ/2` under the following conditions.

1. `n = 1`: iff `a₁ > 0`.
2. `n = 2`: iff `a₁ > 0` and `a₂ > 0`, or `a₁ = 0 < a₂`, or `a₁ < 0`,
   `a₁² < 4a₂` and `|arctan (√(4a₂ - a₁²) / a₁)| > απ/2`.
3. `n = 3` with `D(P) > 0`: iff `a₁ > 0`, `a₃ > 0` and `a₃ < a₁a₂`.
4. `n = 3` with `D(P) < 0`: if `a₁ ≥ 0`, `a₂ ≥ 0`, `a₃ > 0` and `α < 2/3`
   (hence `α < 1`).
5. `n = 3` with `D(P) < 0`: if `a₁ > 0`, `a₂ > 0` and `a₁a₂ = a₃`, for all
   `α ∈ [0, 1)`.
6. Any `n`: `aₙ > 0` (the constant term of a monic `P`) is necessary.

Here `D(P) = 18a₁a₂a₃ + (a₁a₂)² - 4a₃a₁³ - 4a₂³ - 27a₃²` is the discriminant `Cubic.discr` of
the monic cubic `P(λ) = λ³ + a₁λ² + a₂λ + a₃`.

The Routh–Hurwitz conditions are those of
`MetaMathlibExt.routhHurwitzCubic_iff` (cubic) and
`MathlibExt.Biology.Dynamics.PlanarStability.isLinearlyStable_iff` (planar).

Source: E. Ahmed, A. S. Elgazzar, "On fractional order differential equations
model for nonlocal epidemics", Physica A 379 (2007) 607–614, Section 2,
Eqs. (2)–(8), Definition 1 and Proposition 1,
https://doi.org/10.1016/j.physa.2007.01.010.

The source does not prove the case `a₁ = 0 < a₂` of item 2: its
Proposition 1(ii) names only the Routh–Hurwitz conditions and its Eq. (5). -/
public theorem fractional_routh_hurwitz_low_dim :
    (∀ (a₁ α : ℝ), 0 ≤ α → α < 1 →
      (IsFractionallyStable α (Polynomial.X + Polynomial.C a₁) ↔ 0 < a₁))
    ∧ (∀ (a₁ a₂ α : ℝ), 0 ≤ α → α < 1 →
      (IsFractionallyStable α
        (Polynomial.X ^ 2 + Polynomial.C a₁ * Polynomial.X + Polynomial.C a₂) ↔
        ((0 < a₁ ∧ 0 < a₂) ∨ (a₁ = 0 ∧ 0 < a₂) ∨
          (a₁ < 0 ∧ a₁ ^ 2 < 4 * a₂ ∧
            |Real.arctan (Real.sqrt (4 * a₂ - a₁ ^ 2) / a₁)| > α * Real.pi / 2))))
    ∧ (∀ (a₁ a₂ a₃ α : ℝ), 0 ≤ α → α < 1 → 0 < (⟨1, a₁, a₂, a₃⟩ : Cubic ℝ).discr →
      (IsFractionallyStable α
        (Polynomial.X ^ 3 + Polynomial.C a₁ * Polynomial.X ^ 2 +
          Polynomial.C a₂ * Polynomial.X + Polynomial.C a₃) ↔
        (0 < a₁ ∧ 0 < a₃ ∧ a₃ < a₁ * a₂)))
    ∧ (∀ (a₁ a₂ a₃ α : ℝ), 0 ≤ α → α < 2 / 3 →
      (⟨1, a₁, a₂, a₃⟩ : Cubic ℝ).discr < 0 → 0 ≤ a₁ → 0 ≤ a₂ → 0 < a₃ →
      IsFractionallyStable α
        (Polynomial.X ^ 3 + Polynomial.C a₁ * Polynomial.X ^ 2 +
          Polynomial.C a₂ * Polynomial.X + Polynomial.C a₃))
    ∧ (∀ (a₁ a₂ a₃ : ℝ), (⟨1, a₁, a₂, a₃⟩ : Cubic ℝ).discr < 0 → 0 < a₁ → 0 < a₂ →
      a₁ * a₂ = a₃ → ∀ (α : ℝ), 0 ≤ α → α < 1 →
      IsFractionallyStable α
        (Polynomial.X ^ 3 + Polynomial.C a₁ * Polynomial.X ^ 2 +
          Polynomial.C a₂ * Polynomial.X + Polynomial.C a₃))
    ∧ (∀ (P : Polynomial ℝ) (α : ℝ), 0 ≤ α → α < 1 → P.Monic →
      IsFractionallyStable α P → 0 < P.coeff 0)
    := by exact ⟨item1, item2, item3, item4, item5, item6⟩

end WantedExt.Biology.FractionalRouthHurwitzWanted
