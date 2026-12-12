/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! # Deficits of ordered couplings for threshold-bonus assignments -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.SortedAssignmentDeficit

open Finset

/-- **Threshold-bonus value table.** The row and column populations have the same finite
labels. For each level $k$, give a pair $(i,j)$ a bonus $d_k$ if the row passes test $U_k$
and the column passes test $V_k$. Intrinsic row and column rewards may also be added.
For ordered labels, upper sets from two thresholds are nested; more generally the theorem
only requires nesting separately within each test pair. No common ordering of the different
bonus levels is required.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Theorem 17.1.1, p. 299, treats maximum-weight
assignments. This threshold-bonus value table is defined here. -/
def value {I K : Type*} [DecidableEq I] [Fintype K] (a b : I → ℝ) (d : K → ℝ)
    (U V : K → Finset I) (i j : I) := a i + b j+∑ k, if i ∈ U k ∧ j ∈ V k then d k else 0

/-- **Exact welfare loss relative to equal-label assignment.** Let a nonnegative assignment
matrix have identical row and column marginals $p_i$. For each bonus assume $U_k⊆V_k$ or
$V_k⊆U_k$. For all nonnegative bonuses, matching equal labels is optimal. Its welfare gain
over the given matrix is exactly the sum of each bonus times the difference between the
smaller of the two marginal masses and the joint mass in its rectangle. An alternative
assignment ties exactly when every positive-bonus rectangle attains the smaller mass. The
marginals need not be uniform, normalized or positive on every label.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Theorem 17.1.1, p. 299, gives matching-cover
duality. This threshold-deficit formula and its equality condition are proved here. -/
theorem deficit {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K] (p a b : I → ℝ)
    (P : I → I → ℝ) (nn : ∀ i j, 0 ≤ P i j) (row : ∀ i, (∑ j, P i j) = p i)
    (col : ∀ j, (∑ i, P i j) = p j) (U V : K → Finset I) (d : K → ℝ) (pos : ∀ k, 0 ≤ d k)
    (nested : ∀ k, U k ⊆ V k ∨ V k ⊆ U k) :
    let m := fun S : Finset I => ∑ i ∈ S, p i
    let rect := fun k => ∑ i ∈ U k,∑ j ∈ V k, P i j
    let short := fun k => min (m (U k)) (m (V k)) - rect k
    let W := value a b d U V
    let loss := (∑ i, p i * W i i) - (∑ i,∑ j, P i j * W i j)
    loss = (∑ k, d k * short k) ∧ 0 ≤ loss ∧ (loss=0 ↔ ∀ k, 0 < d k → short k=0) := by
  intro m rect short W loss
  have pn i : 0 ≤ p i := row i ▸ sum_nonneg (fun j _ => nn i j)
  have mono {S T : Finset I} (sub : S ⊆ T) : m S ≤ m T :=
    sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => pn i)
  have diag (k) : (∑ i, p i * (if i ∈ U k ∧ i ∈ V k then d k else 0)) =
      min (m (U k)) (m (V k)) * d k := by
    have term (i) : p i * (if i ∈ U k ∧ i ∈ V k then d k else 0) =
        if i ∈ U k ∩ V k then p i * d k else 0 := by simp [mem_inter, mul_ite]
    simp_rw [term]; rw [← sum_filter]; simp only [← sum_mul]
    rcases nested k with h | h
    · rw [inter_eq_left.mpr h, min_eq_left (mono h)]; simp [m]
    · rw [inter_eq_right.mpr h, min_eq_right (mono h)]; simp [m]
  have joint (k) : (∑ i,∑ j, P i j * (if i ∈ U k ∧ j ∈ V k then d k else 0)) = rect k * d k := by
    have inner (i) : (∑ j, P i j * (if i ∈ U k ∧ j ∈ V k then d k else 0)) =
        if i ∈ U k then (∑ j ∈ V k, P i j) * d k else 0 := by
      by_cases u : i ∈ U k
      · simp only [u, true_and, ite_true, mul_ite, mul_zero]; rw [← sum_filter]; simp [sum_mul]
      · simp [u]
    simp_rw [inner]; rw [← sum_filter]; simp [rect, sum_mul]
  have gaps (k) : 0 ≤ short k := by
    apply sub_nonneg.mpr; apply le_min
    · apply sum_le_sum; intro i _; rw [← row i]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => nn i j)
    · dsimp [rect, m]; rw [sum_comm]; apply sum_le_sum; intro j _; rw [← col j]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => nn i j)
  have id : loss = ∑ k, d k * short k := by
    dsimp [loss, W, value]; simp_rw [mul_add, mul_sum, sum_add_distrib]
    have one : (∑ i,∑ j, P i j * a i) = ∑ i, p i * a i := by simp_rw [← sum_mul, row]
    have two : (∑ i,∑ j, P i j * b j) = ∑ j, p j * b j := by rw [sum_comm]; simp_rw [← sum_mul, col]
    rw [one, two]; simp only [add_sub_add_left_eq_sub]
    rw [sum_comm (f := fun i k => p i * (if i ∈ U k ∧ i ∈ V k then d k else 0))]
    have reorder (F : I → I → K → ℝ) : (∑ i,∑ j,∑ k, F i j k) = ∑ k,∑ i,∑ j, F i j k := by
      simp_rw [sum_comm (f := fun j k => F _ j k)]; rw [sum_comm]
    rw [reorder,← sum_sub_distrib]; apply sum_congr rfl; intro k _
    rw [diag, joint]; dsimp [short]; ring
  rw [id]; have terms k : 0 ≤ d k * short k := mul_nonneg (pos k) (gaps k)
  refine ⟨rfl, sum_nonneg (fun k _ => terms k), ?_⟩
  rw [sum_eq_zero_iff_of_nonneg (fun k _ => terms k)]
  constructor
  · intro zero k dk; exact (mul_eq_zero.mp (zero k (mem_univ k))).resolve_left dk.ne'
  · intro tight k _; rcases (pos k).eq_or_lt with h | h
    · rw [← h, zero_mul]
    · rw [tight k h, mul_zero]

end MathlibExt.GameTheory.SortedAssignmentDeficit
