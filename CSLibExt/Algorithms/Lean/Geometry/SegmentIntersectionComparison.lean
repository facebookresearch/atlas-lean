/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Geometry.SegmentIntersection
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Tauto

/-!
# Degree-five comparison of segment intersections

Each nonparallel pair has a common quadratic denominator and two cubic numerators.
The sign of a cross-multiplied difference decides the order after accounting for
both denominator signs. Vertical lines do not need a special formula.
-/

public section

namespace Cslib.Algorithms.Lean.Geometry

open MvPolynomial

set_option autoImplicit false

/-- Each pair is given by four endpoints, first for one segment and then for the other.
The eight coordinate slots within a pair alternate between horizontal and vertical. -/
@[expose] def intersectionComparisonCoords (p : Fin 2 → Fin 4 → ℝ × ℝ) : Fin 2 × Fin 8 → ℝ :=
  fun i ↦ ![(p i.1 0).1, (p i.1 0).2, (p i.1 1).1, (p i.1 1).2,
    (p i.1 2).1, (p i.1 2).2, (p i.1 3).1, (p i.1 3).2] i.2

private abbrev Coord := Fin 2 × Fin 8
private abbrev Poly := MvPolynomial Coord ℤ

/-- The determinant of the two line directions `a - b` and `d - c` for pair `i`. -/
@[expose] noncomputable def intersectionDenominator (i : Fin 2) : MvPolynomial (Fin 2 × Fin 8) ℤ :=
  (X (i, 0) - X (i, 2)) * (X (i, 7) - X (i, 5)) -
    (X (i, 1) - X (i, 3)) * (X (i, 6) - X (i, 4))

/-- The numerator for a coordinate of the intersection, with `false` for the horizontal
and `true` for the vertical coordinate. Its denominator is `intersectionDenominator i`. -/
@[expose] noncomputable def intersectionNumerator (i : Fin 2) (vertical : Bool) :
    MvPolynomial (Fin 2 × Fin 8) ℤ :=
  let detAB : MvPolynomial (Fin 2 × Fin 8) ℤ := X (i, 0) * X (i, 3) - X (i, 1) * X (i, 2)
  let detCD : MvPolynomial (Fin 2 × Fin 8) ℤ := X (i, 4) * X (i, 7) - X (i, 5) * X (i, 6)
  match vertical with
  | false => detAB * (X (i, 6) - X (i, 4)) + (X (i, 0) - X (i, 2)) * detCD
  | true => detAB * (X (i, 7) - X (i, 5)) + (X (i, 1) - X (i, 3)) * detCD

/-- The cross-multiplied difference `N₀ D₁ - N₁ D₀` for a coordinate. -/
@[expose] noncomputable def intersectionComparisonGap (vertical : Bool) :
    MvPolynomial (Fin 2 × Fin 8) ℤ :=
  intersectionNumerator 0 vertical * intersectionDenominator 1 -
    intersectionNumerator 1 vertical * intersectionDenominator 0

private theorem diff_degree (i j : Coord) : (X i - X j : Poly).totalDegree ≤ 1 :=
  (totalDegree_sub _ _).trans (by simp)

private theorem mul_degree_le {f g : Poly} {a b : ℕ}
    (hf : f.totalDegree ≤ a) (hg : g.totalDegree ≤ b) : (f * g).totalDegree ≤ a + b :=
  (totalDegree_mul _ _).trans (add_le_add hf hg)

private theorem det_degree_le {f g h k : Poly} (hf : f.totalDegree ≤ 1)
    (hg : g.totalDegree ≤ 1) (hh : h.totalDegree ≤ 1) (hk : k.totalDegree ≤ 1) :
    (f * g - h * k).totalDegree ≤ 2 :=
  (totalDegree_sub _ _).trans (max_le (mul_degree_le hf hg) (mul_degree_le hh hk))

private theorem denominator_degree (i : Fin 2) : (intersectionDenominator i).totalDegree ≤ 2 := by
  unfold intersectionDenominator
  exact det_degree_le (diff_degree _ _) (diff_degree _ _) (diff_degree _ _) (diff_degree _ _)

private theorem numerator_degree (i : Fin 2) (v : Bool) :
    (intersectionNumerator i v).totalDegree ≤ 3 := by
  have linear (j : Fin 8) : (X (i, j) : Poly).totalDegree ≤ 1 := by simp
  have ab : (X (i, 0) * X (i, 3) - X (i, 1) * X (i, 2) : Poly).totalDegree ≤ 2 :=
    det_degree_le (linear 0) (linear 3) (linear 1) (linear 2)
  have cd : (X (i, 4) * X (i, 7) - X (i, 5) * X (i, 6) : Poly).totalDegree ≤ 2 :=
    det_degree_le (linear 4) (linear 7) (linear 5) (linear 6)
  cases v
  · exact (totalDegree_add _ _).trans (max_le (mul_degree_le ab (diff_degree (i, 6) (i, 4)))
      (mul_degree_le (diff_degree (i, 0) (i, 2)) cd))
  · exact (totalDegree_add _ _).trans (max_le (mul_degree_le ab (diff_degree (i, 7) (i, 5)))
      (mul_degree_le (diff_degree (i, 1) (i, 3)) cd))

private theorem gap_degree (v : Bool) : (intersectionComparisonGap v).totalDegree ≤ 5 :=
  (totalDegree_sub _ _).trans (max_le
    (mul_degree_le (numerator_degree 0 v) (denominator_degree 1))
    (mul_degree_le (numerator_degree 1 v) (denominator_degree 0)))

/-- Evaluate an integral coordinate polynomial on real Cartesian coordinates. -/
@[expose] noncomputable def evalIntersectionPolynomial (p : Fin 2 → Fin 4 → ℝ × ℝ) :
    MvPolynomial (Fin 2 × Fin 8) ℤ →+* ℝ :=
  eval₂Hom (Int.castRingHom ℝ) (intersectionComparisonCoords p)

private theorem cross_eq_of_mem_segment {a b u : ℝ × ℝ} (hu : u ∈ segment ℝ a b) :
    cross (a - b) u = cross a b := by
  have hz := direction_eq_zero_of_mem hu
  simp only [direction, cross_apply, Prod.fst_sub, Prod.snd_sub] at hz ⊢
  linear_combination hz

private theorem intersection_coords (p : Fin 2 → Fin 4 → ℝ × ℝ) (i : Fin 2) (u : ℝ × ℝ)
    (hu₁ : u ∈ segment ℝ (p i 0) (p i 1)) (hu₂ : u ∈ segment ℝ (p i 2) (p i 3))
    (hn : evalIntersectionPolynomial p (intersectionDenominator i) ≠ 0) :
    u.1 = evalIntersectionPolynomial p (intersectionNumerator i false) /
        evalIntersectionPolynomial p (intersectionDenominator i) ∧
    u.2 = evalIntersectionPolynomial p (intersectionNumerator i true) /
        evalIntersectionPolynomial p (intersectionDenominator i) := by
  have h₁ := cross_eq_of_mem_segment hu₁
  have h₂ := cross_eq_of_mem_segment hu₂
  simp only [cross_apply, Prod.fst_sub, Prod.snd_sub] at h₁ h₂
  constructor
  · apply (eq_div_iff hn).2
    simp [evalIntersectionPolynomial, intersectionComparisonCoords, intersectionNumerator,
      intersectionDenominator]
    linear_combination (p i 3).1 * h₁ - (p i 2).1 * h₁ + (p i 0).1 * h₂ - (p i 1).1 * h₂
  · apply (eq_div_iff hn).2
    simp [evalIntersectionPolynomial, intersectionComparisonCoords, intersectionNumerator,
      intersectionDenominator]
    linear_combination (p i 3).2 * h₁ - (p i 2).2 * h₁ + (p i 0).2 * h₂ - (p i 1).2 * h₂

/-- The strict comparison test on the three signs of `N₀ D₁ - N₁ D₀`, `D₀`, and `D₁`.
Equal denominator signs preserve the inequality; opposite signs reverse it. -/
@[expose] def intersectionGapIsLess (gap d₀ d₁ : ℝ) : Prop :=
  (gap < 0 ∧ ((0 < d₀ ∧ 0 < d₁) ∨ (d₀ < 0 ∧ d₁ < 0))) ∨
    (0 < gap ∧ ((0 < d₀ ∧ d₁ < 0) ∨ (d₀ < 0 ∧ 0 < d₁)))

private theorem div_lt_div_iff_gap (n₀ n₁ d₀ d₁ : ℝ) (h₀ : d₀ ≠ 0) (h₁ : d₁ ≠ 0) :
    n₀ / d₀ < n₁ / d₁ ↔ intersectionGapIsLess (n₀ * d₁ - n₁ * d₀) d₀ d₁ := by
  rw [← sub_neg, div_sub_div _ _ h₀ h₁, mul_comm d₀ n₁, div_neg_iff, mul_pos_iff, mul_neg_iff]
  unfold intersectionGapIsLess
  tauto

private theorem div_eq_div_iff_gap (n₀ n₁ d₀ d₁ : ℝ) (h₀ : d₀ ≠ 0) (h₁ : d₁ ≠ 0) :
    n₀ / d₀ = n₁ / d₁ ↔ n₀ * d₁ - n₁ * d₀ = 0 := by
  rw [← sub_eq_zero, div_sub_div _ _ h₀ h₁, mul_comm d₀ n₁, div_eq_zero_iff]
  simp [mul_ne_zero h₀ h₁]

/-- **Comparing segment intersection points needs only polynomials of degree at most five.**
The two nonparallel pairs have intersection points `u₀` and `u₁` in both respective segments.
Each coordinate is an integral-coefficient polynomial of total degree at most three divided by
a nonzero polynomial of degree at most two. Their cross-multiplied difference has degree at most
five. The strict lexicographic comparison tests the horizontal difference first, using the
vertical difference only when the horizontal difference is zero. Each strict test uses the
signs of the gap and the two denominators. The statement does not apply to parallel or
coincident lines or assert a lower bound on the degree.

Source: Bernd Gärtner and Michael Hoffmann, *Computational Geometry*, ETH Zürich, autumn 2013,
Chapter 5, §5.4, Proposition 5.15, printed p. 48 (upper bound only):
https://ti.inf.ethz.ch/ew/courses/CG13/lecture/Chapter%205.pdf. -/
theorem segment_intersection_comparison_degree_le_five
    (p : Fin 2 → Fin 4 → ℝ × ℝ) (u : Fin 2 → ℝ × ℝ)
    (hfirst : ∀ i, u i ∈ segment ℝ (p i 0) (p i 1))
    (hsecond : ∀ i, u i ∈ segment ℝ (p i 2) (p i 3))
    (hn : ∀ i, evalIntersectionPolynomial p (intersectionDenominator i) ≠ 0) :
    let ev := evalIntersectionPolynomial p
    let d₀ := ev (intersectionDenominator 0)
    let d₁ := ev (intersectionDenominator 1)
    let gx := ev (intersectionComparisonGap false)
    let gy := ev (intersectionComparisonGap true)
    (∀ i, (intersectionDenominator i).totalDegree ≤ 2) ∧
    (∀ i v, (intersectionNumerator i v).totalDegree ≤ 3) ∧
    (∀ v, (intersectionComparisonGap v).totalDegree ≤ 5) ∧
    (∀ i, (u i).1 = ev (intersectionNumerator i false) / ev (intersectionDenominator i) ∧
      (u i).2 = ev (intersectionNumerator i true) / ev (intersectionDenominator i)) ∧
    (((u 0).1 < (u 1).1 ∨ ((u 0).1 = (u 1).1 ∧ (u 0).2 < (u 1).2)) ↔
      intersectionGapIsLess gx d₀ d₁ ∨ (gx = 0 ∧ intersectionGapIsLess gy d₀ d₁)) := by
  let h i := intersection_coords p i (u i) (hfirst i) (hsecond i) (hn i)
  refine ⟨denominator_degree, numerator_degree, gap_degree, h, ?_⟩
  rw [(h 0).1, (h 1).1, (h 0).2, (h 1).2, div_lt_div_iff_gap _ _ _ _ (hn 0) (hn 1),
    div_eq_div_iff_gap _ _ _ _ (hn 0) (hn 1), div_lt_div_iff_gap _ _ _ _ (hn 0) (hn 1)]
  simp only [intersectionComparisonGap, map_sub, map_mul]

private theorem mul_abs_bound {x y a b : ℤ} (hx : |x| ≤ a) (hy : |y| ≤ b) :
    |x * y| ≤ a * b := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

private theorem add_abs_bound {x y a b : ℤ} (hx : |x| ≤ a) (hy : |y| ≤ b) :
    |x + y| ≤ a + b :=
  (abs_add_le x y).trans (add_le_add hx hy)

private theorem sub_abs_bound {x y a b : ℤ} (hx : |x| ≤ a) (hy : |y| ≤ b) :
    |x - y| ≤ a + b := by
  rw [sub_eq_add_neg]
  exact add_abs_bound hx (by simpa only [abs_neg] using hy)

private theorem int_gap_bound (z : Coord → ℤ) (v : Bool) (δ h : ℤ)
    (hδ : ∀ (i : Fin 2) (j k : Fin 8), |z (i, j) - z (i, k)| ≤ δ)
    (hab : ∀ i : Fin 2, |z (i, 0) * z (i, 3) - z (i, 1) * z (i, 2)| ≤ h)
    (hcd : ∀ i : Fin 2, |z (i, 4) * z (i, 7) - z (i, 5) * z (i, 6)| ≤ h) :
    |eval z (intersectionComparisonGap v)| ≤ 8 * δ ^ 3 * h := by
  have hd (i : Fin 2) : |eval z (intersectionDenominator i)| ≤ δ * δ + δ * δ := by
    simpa only [intersectionDenominator, map_sub, map_mul, eval_X] using
      sub_abs_bound (mul_abs_bound (hδ i 0 2) (hδ i 7 5)) (mul_abs_bound (hδ i 1 3) (hδ i 6 4))
  have hn (i : Fin 2) : |eval z (intersectionNumerator i v)| ≤ h * δ + δ * h := by
    cases v
    · simpa only [intersectionNumerator, map_add, map_sub, map_mul, eval_X] using
        add_abs_bound (mul_abs_bound (hab i) (hδ i 6 4)) (mul_abs_bound (hδ i 0 2) (hcd i))
    · simpa only [intersectionNumerator, map_add, map_sub, map_mul, eval_X] using
        add_abs_bound (mul_abs_bound (hab i) (hδ i 7 5)) (mul_abs_bound (hδ i 1 3) (hcd i))
  calc
    |eval z (intersectionComparisonGap v)| ≤
        (h * δ + δ * h) * (δ * δ + δ * δ) + (h * δ + δ * h) * (δ * δ + δ * δ) := by
      simpa only [intersectionComparisonGap, map_sub, map_mul] using
        sub_abs_bound (mul_abs_bound (hn 0) (hd 1)) (mul_abs_bound (hn 1) (hd 0))
    _ = 8 * δ ^ 3 * h := by ring

/-- For integer input coordinates bounded in absolute value by `M ≥ 0`, each comparison gap
has magnitude at most `128 * M ^ 5`. This is a bound of `2 ^ (5*b+7)` when `M = 2 ^ b`.
If every coordinate lies in `[0, M]`, the sharper bound `8 * M ^ 5` applies. These are
integer magnitude bounds for the determinant formulas, not a model of floating-point arithmetic.

Source: Bernd Gärtner and Michael Hoffmann, *Computational Geometry*, ETH Zürich, autumn 2013,
Chapter 5, §5.4, printed pp. 47–49 (bit-size discussion and remark after Proposition 5.15).
The explicit constants here come from bounding the products and sums in the formulas. -/
theorem abs_eval_intersectionComparisonGap_le (z : Fin 2 × Fin 8 → ℤ) (v : Bool) (M : ℤ)
    (hM : 0 ≤ M) (hz : ∀ i, |z i| ≤ M) :
    |eval z (intersectionComparisonGap v)| ≤ 128 * M ^ 5 ∧
      ((∀ i, 0 ≤ z i) → |eval z (intersectionComparisonGap v)| ≤ 8 * M ^ 5) := by
  have detBound (i : Fin 2) (a b c d : Fin 8) :
      |z (i, a) * z (i, b) - z (i, c) * z (i, d)| ≤ 2 * M ^ 2 := by
    calc
      _ ≤ M * M + M * M := sub_abs_bound (mul_abs_bound (hz _) (hz _))
        (mul_abs_bound (hz _) (hz _))
      _ = _ := by ring
  have diffBound (i : Fin 2) (a b : Fin 8) : |z (i, a) - z (i, b)| ≤ 2 * M := by
    have h := sub_abs_bound (hz (i, a)) (hz (i, b))
    omega
  constructor
  · calc
      _ ≤ 8 * (2 * M) ^ 3 * (2 * M ^ 2) :=
        int_gap_bound z v _ _ diffBound (fun i ↦ detBound i 0 3 1 2)
          (fun i ↦ detBound i 4 7 5 6)
      _ = _ := by ring
  · intro hp
    have zUpper (i : Coord) : z i ≤ M := (le_abs_self _).trans (hz i)
    have posDiff (i : Fin 2) (a b : Fin 8) : |z (i, a) - z (i, b)| ≤ M :=
      abs_le.2 ⟨by linarith [hp (i, a), zUpper (i, b)], by linarith [zUpper (i, a), hp (i, b)]⟩
    have posProd (i : Fin 2) (a b : Fin 8) : 0 ≤ z (i, a) * z (i, b) ∧
        z (i, a) * z (i, b) ≤ M ^ 2 := by
      rw [pow_two]
      exact ⟨mul_nonneg (hp _) (hp _), mul_le_mul (zUpper _) (zUpper _) (hp _) hM⟩
    have posDet (i : Fin 2) (a b c d : Fin 8) :
        |z (i, a) * z (i, b) - z (i, c) * z (i, d)| ≤ M ^ 2 := by
      have h₁ := posProd i a b
      have h₂ := posProd i c d
      exact abs_le.2 ⟨by linarith [h₁.1, h₂.2], by linarith [h₁.2, h₂.1]⟩
    calc
      _ ≤ 8 * M ^ 3 * M ^ 2 := int_gap_bound z v _ _ posDiff
        (fun i ↦ posDet i 0 3 1 2) (fun i ↦ posDet i 4 7 5 6)
      _ = _ := by ring

end Cslib.Algorithms.Lean.Geometry
