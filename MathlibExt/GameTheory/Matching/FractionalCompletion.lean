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

/-! # Proportional residuals for fractional assignments -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.FractionalCompletion

open Finset
variable {I : Type*} [Fintype I]

/-- **Proportional completion of a square fractional assignment.** On a finite common index
set, subtract each row and column total from one. To each entry add the product of its two
deficits divided by the total row deficit. Real division by zero is zero, so no entries are
changed if all margins of the original matrix are already one.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 17.3, p. 311, asks for a doubly stochastic
matrix dominating a nonnegative matrix with margins at most one. This formula is defined here. -/
def complete (A : I → I → ℝ) (i j : I) :=
  A i j + (1-∑ k, A i k) * (1-∑ k, A k j) / (∑ u, (1-∑ k, A u k))

/-- **Existence with no change on saturated margins.** For a finite square nonnegative real
matrix with all row and column sums at most one, the proportional completion dominates it,
is nonnegative, and has every margin equal to one. An entry is unchanged exactly when its
row or its column was already full. This includes the case of zero total deficit.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 17.3, p. 311, asks for existence of a
majorizing matrix. The explicit construction and the exact unchanged-entry test are proved here. -/
theorem margins (A : I → I → ℝ) (ha : ∀ i j, 0 ≤ A i j) (hr : ∀ i, (∑ j, A i j) ≤ 1)
    (hc : ∀ j, (∑ i, A i j) ≤ 1) :
    (∀ i j, 0 ≤ complete A i j ∧ A i j ≤ complete A i j) ∧
    (∀ i, (∑ j, complete A i j)=1) ∧ (∀ j, (∑ i, complete A i j)=1) ∧
    (∀ i j, complete A i j = A i j ↔ (∑ k, A i k)=1 ∨ (∑ k, A k j)=1) := by
  let r := fun i => 1-∑ k, A i k
  let c := fun j => 1-∑ k, A k j
  let T := ∑ u, r u
  have rc : (∑ j, c j) = T := by dsimp [r, c, T]; simp only [sum_sub_distrib]; rw [sum_comm]
  have rn (i : I) : 0 ≤ r i := sub_nonneg.mpr (hr i)
  have cn (j : I) : 0 ≤ c j := sub_nonneg.mpr (hc j)
  have tn : 0 ≤ T := sum_nonneg fun i _ => rn i
  have single (i : I) : r i ≤ T := single_le_sum (fun i _ => rn i) (mem_univ i)
  have eq (i j : I) : complete A i j = A i j + r i * c j / T := rfl
  have rr (i : I) : (∑ j, r i * c j / T) = r i := by
    rw [← sum_div,← mul_sum, rc]; rcases tn.eq_or_lt with t|t
    · have z : r i = 0 := le_antisymm (by linarith [single i]) (rn i); simp [z]
    · field_simp
  have cc (j : I) : (∑ i, r i * c j / T) = c j := by
    rw [← sum_div,← sum_mul]; change T * c j / T = c j
    rcases tn.eq_or_lt with t|t
    · have z := single_le_sum (fun j _ => cn j) (mem_univ j); rw [rc] at z
      have c0 : c j = 0 := le_antisymm (by linarith) (cn j); simp [c0]
    · field_simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j; rw [eq]; have inc : 0 ≤ r i * c j / T := div_nonneg (mul_nonneg (rn i) (cn j)) tn
    exact ⟨add_nonneg (ha i j) inc, le_add_of_nonneg_right inc⟩
  · intro i; simp_rw [eq]; rw [sum_add_distrib, rr]; dsimp [r]; ring
  · intro j; simp_rw [eq]; rw [sum_add_distrib, cc]; dsimp [c]; ring
  · intro i j; rw [eq, add_eq_left]; change r i * c j / T=0 ↔ _
    by_cases t : T=0
    · have z := le_antisymm (by linarith [single i] : r i ≤ 0) (rn i)
      have full : (∑ k, A i k)=1 := by dsimp [r] at z; linarith
      simp [full, t]
    · rw [div_eq_zero_iff, mul_eq_zero]; simp only [t, or_false]
      dsimp [r, c]; constructor <;> rintro (a|b)
      · left; linarith
      · right; linarith
      · left; linarith
      · right; linarith

/-- **Uniqueness of the rank-at-most-one increment.** For any finite square real matrix with
margins at most one, consider a dominating matrix whose margins are all one. It equals the
proportional completion if and only if every two-by-two minor of its increment is zero. In
particular no strict positivity of the deficits or of individual entries is required.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 17.3, p. 311, asks for a completion, not
uniqueness. The rank condition singling out this particular completion is proved here. -/
theorem unique_increment (A B : I → I → ℝ) (dom : ∀ i j, A i j ≤ B i j)
    (rows : ∀ i, (∑ j, B i j) = 1) (cols : ∀ j, (∑ i, B i j) = 1) :
    let D := fun i j => B i j - A i j
    B=complete A ↔ ∀ i j u v, D i j * D u v = D i v * D u j := by
  intro D
  constructor
  · rintro rfl i j u v; dsimp [D, complete]; ring
  · intro minor; funext i j
    let T := ∑ u, (1-∑ k, A u k)
    have row (u : I) : (∑ k, D u k)=1-∑ k, A u k := by dsimp [D]; rw [sum_sub_distrib, rows]
    have col (v : I) : (∑ k, D k v)=1-∑ k, A k v := by dsimp [D]; rw [sum_sub_distrib, cols]
    have e : D i j * T = (1-∑ k, A i k) * (1-∑ k, A k j) := by
      change D i j * (∑ u, (1-∑ k, A u k)) = _
      calc
        _ = ∑ u,∑ v, D i j * D u v := by simp_rw [← mul_sum, row]
        _ = ∑ u,∑ v, D i v * D u j := by simp_rw [minor i j]
        _ = _ := by simp_rw [← sum_mul, row]; rw [← mul_sum, col]
    by_cases z : T=0
    · have nn (u v : I) : 0 ≤ D u v := sub_nonneg.mpr (dom u v)
      have le1 := single_le_sum (fun v _ => nn i v) (mem_univ j)
      have le2 := single_le_sum (fun u _ => sum_nonneg (s := univ) fun v _ => nn u v) (mem_univ i)
      simp_rw [row] at le2; rw [row] at le1; change _ ≤ T at le2
      have dij : D i j=0 := le_antisymm (by linarith) (nn i j)
      change B i j = A i j + _ / T; rw [z, div_zero, add_zero]; exact sub_eq_zero.mp dij
    · change B i j = A i j + _ / T; rw [← e, mul_div_cancel_right₀ _ z]; dsimp [D]; ring

end MathlibExt.GameTheory.FractionalCompletion
