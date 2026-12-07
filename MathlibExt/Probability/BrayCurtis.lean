/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import MathlibExt.Probability.MarkovMixing

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith

/-!
# Bray–Curtis dissimilarity

For nonnegative real abundance vectors $x,y$ indexed by the same finite type, Bray–Curtis
compares the sum of absolute coordinate differences with the combined total abundance. It is
symmetric, is unchanged by common positive rescaling, and lies in $[0,1]$. For positive combined
total it is zero precisely for identical vectors and one precisely for disjoint positive supports.
When the vectors have the same positive total it equals the finite total variation of their
normalized vectors. This is not a metric: the triangle inequality can fail.

The definition uses ordinary real division, so it evaluates to zero at a zero denominator;
this is a Lean convention, not part of the ecological definition. The finite-vector formula
is given in the `vegan` reference for `vegdist` (method `bray`).
-/

@[expose] public section

namespace MathlibExt.Probability

open Finset

variable {ι : Type*} [Fintype ι]

/-- **Bray–Curtis dissimilarity.** For two nonnegative real vectors $x,y$ on the same finite
index type, with positive combined total, the dissimilarity is
$\sum_i |x_i-y_i|/\sum_i (x_i+y_i)$. This real-valued definition also accepts signed vectors
and evaluates to zero when the denominator is zero, including when both vectors are zero.

Source: J. R. Bray and J. T. Curtis, *An Ordination of the Upland Forest Communities of Southern
Wisconsin*, Ecological Monographs 27 (1957), 325–349, doi:10.2307/1942268 (historical attribution);
the finite-vector quotient is given in the `vegan` reference for `vegdist`, method `bray`. -/
noncomputable def brayCurtis (x y : ι → ℝ) : ℝ :=
  (∑ i, |x i - y i|) / (∑ i, (x i + y i))

/-- Bray–Curtis is symmetric in the two input vectors, even for signed inputs. -/
theorem brayCurtis_comm (x y : ι → ℝ) : brayCurtis x y = brayCurtis y x := by
  unfold brayCurtis
  congr 1
  · exact sum_congr rfl fun i _ => abs_sub_comm _ _
  · exact sum_congr rfl fun i _ => add_comm _ _

/-- The Bray–Curtis dissimilarity of a real vector from itself is zero. -/
@[simp] theorem brayCurtis_self (x : ι → ℝ) : brayCurtis x x = 0 := by
  simp [brayCurtis]

private theorem abs_sub_eq_add_sub_twice_min (a b : ℝ) : |a - b| = a + b - 2 * min a b := by
  rcases le_total a b with hab | hba
  · rw [abs_of_nonpos (sub_nonpos.mpr hab), min_eq_left hab]
    linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr hba), min_eq_right hba]
    linarith

/-- **Overlap formula for Bray–Curtis.** If two real vectors $x,y$ on a finite type have
positive combined total $s=\sum_i(x_i+y_i)$, their dissimilarity is
$1-2\sum_i\min(x_i,y_i)/s$. For nonnegative vectors the minimum in each coordinate is the
shared abundance. The algebraic identity does not require nonnegative coordinates. -/
theorem brayCurtis_eq_one_sub_overlap (x y : ι → ℝ) (hs : 0 < ∑ i, (x i + y i)) :
    brayCurtis x y = 1 - 2 * (∑ i, min (x i) (y i)) / (∑ i, (x i + y i)) := by
  simp only [brayCurtis, abs_sub_eq_add_sub_twice_min, sum_sub_distrib, ← mul_sum, sub_div,
    div_self hs.ne']

/-- The Bray–Curtis dissimilarity of two nonnegative real vectors on a finite type lies
between zero and one, inclusive. The zero combined-total case uses the value zero. -/
theorem brayCurtis_bounds (x y : ι → ℝ) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) :
    0 ≤ brayCurtis x y ∧ brayCurtis x y ≤ 1 := by
  have hs₀ : 0 ≤ ∑ i, (x i + y i) := sum_nonneg fun i _ => add_nonneg (hx i) (hy i)
  refine ⟨div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) hs₀, ?_⟩
  rcases hs₀.eq_or_lt with hs | hs
  · simp [brayCurtis, hs.symm]
  · rw [brayCurtis_eq_one_sub_overlap x y hs]
    exact sub_le_self _ (div_nonneg
      (mul_nonneg (by norm_num) (sum_nonneg fun i _ => le_min (hx i) (hy i))) hs.le)

/-- On two real vectors with positive combined total, Bray–Curtis is zero exactly when all
coordinates agree. The assumption excludes totalization at a zero denominator. -/
theorem brayCurtis_eq_zero_iff (x y : ι → ℝ) (hs : 0 < ∑ i, (x i + y i)) :
    brayCurtis x y = 0 ↔ x = y := by
  constructor
  · intro h
    have hz : (∑ i, |x i - y i|) = 0 := (div_eq_zero_iff.mp h).resolve_right hs.ne'
    funext i
    have hi := (sum_eq_zero_iff_of_nonneg (fun j _ => abs_nonneg (x j - y j))).mp hz i
      (mem_univ i)
    exact sub_eq_zero.mp (abs_eq_zero.mp hi)
  · rintro rfl
    exact brayCurtis_self x

/-- For nonnegative real vectors with positive combined total, Bray–Curtis is one exactly
when the two vectors have disjoint positive supports: at each coordinate one input is zero. -/
theorem brayCurtis_eq_one_iff (x y : ι → ℝ) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hs : 0 < ∑ i, (x i + y i)) :
    brayCurtis x y = 1 ↔ ∀ i, x i = 0 ∨ y i = 0 := by
  rw [brayCurtis_eq_one_sub_overlap x y hs, sub_eq_self, div_eq_zero_iff,
    mul_eq_zero, or_iff_left hs.ne']
  simp only [two_ne_zero, false_or]
  rw [sum_eq_zero_iff_of_nonneg (fun i _ => le_min (hx i) (hy i))]
  simp only [mem_univ, true_implies]
  refine forall_congr' fun i => ?_
  rcases le_total (x i) (y i) with hxy | hyx
  · rw [min_eq_left hxy]
    exact ⟨Or.inl, fun h => h.elim id fun h => le_antisymm (hxy.trans_eq h) (hx i)⟩
  · rw [min_eq_right hyx]
    exact ⟨Or.inr, fun h => h.elim (fun h => le_antisymm (hyx.trans_eq h) (hy i)) id⟩

/-- Multiplying every coordinate of both real vectors by the same positive scalar leaves
Bray–Curtis unchanged. This includes inputs with zero combined total by totalized division. -/
theorem brayCurtis_mul (x y : ι → ℝ) {c : ℝ} (hc : 0 < c) :
    brayCurtis (fun i => c * x i) (fun i => c * y i) = brayCurtis x y := by
  unfold brayCurtis
  simp only [← mul_sub, ← mul_add, abs_mul, abs_of_pos hc, ← mul_sum]
  exact mul_div_mul_left _ _ hc.ne'

/-- **Equal-total Bray–Curtis is finite total variation.** If two real vectors on a finite
index type both have the same positive total $c$, their Bray–Curtis dissimilarity is half
the sum of absolute coordinate differences between $x/c$ and $y/c$, expressed by
`MarkovMixing.tvDist`. For nonnegative inputs the normalized vectors are probability masses. -/
theorem brayCurtis_eq_tvDist_of_sum_eq (x y : ι → ℝ) {c : ℝ} (hc : 0 < c)
    (hx : (∑ i, x i) = c) (hy : (∑ i, y i) = c) :
    brayCurtis x y = MarkovMixing.tvDist (fun i => x i / c) (fun i => y i / c) := by
  rw [brayCurtis, sum_add_distrib, hx, hy, MarkovMixing.tvDist_eq_sum_abs_sub_div_two]
  simp_rw [← sub_div, abs_div, abs_of_pos hc, ← sum_div]
  rw [div_div, mul_two]

end MathlibExt.Probability
