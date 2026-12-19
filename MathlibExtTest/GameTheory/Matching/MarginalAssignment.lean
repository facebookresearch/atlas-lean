/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.Matching.MarginalAssignment
import Mathlib.Tactic

/-!
**Marginals require reoptimizing the assignment after a row or column changes.**
Use rows $(8,6)$ and $(5,2)$. The optimal assignment crosses the two buyers, earning eleven.
After zeroing the second row an optimal assignment is diagonal, earning eight. Lowest
original prices still support that changed assignment, but are not its lowest prices.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Theorem 17.2.6, Claim 17.2.8 and Corollary 17.2.9,
pp. 302–304, give the marginal and support statements. The numerical market is checked here. -/

namespace MathlibExtTest.GameTheory.Matching.MarginalAssignment

open MathlibExt.GameTheory.Matching.MarginalAssignment Finset

private def flip : Equiv.Perm Bool := Equiv.swap false true
private def V (i j : Bool) : ℝ := if i then (if j then 2 else 5) else (if j then 6 else 8)

private theorem two (F : Bool → Bool → ℝ) : welfare F =
    max (F false false + F true true) (F false true + F true false) := by
  classical
  unfold welfare; apply le_antisymm
  · apply sup'_le; intro L _
    have eq : L = Equiv.refl _ ∨ L = flip := by
      cases h : L false with
      | false =>
        left; ext i; cases i
        · exact h
        · cases e : L true with
          | false => exact Bool.noConfusion (L.injective (e.trans h.symm))
          | true => rfl
      | true =>
        right; ext i; cases i
        · simpa [flip] using h
        · cases e : L true with
          | false => rfl
          | true => exact Bool.noConfusion (L.injective (e.trans h.symm))
    obtain rfl | rfl := eq <;> simp [flip, add_comm]
  · apply max_le
    · simp [add_comm]; exact ⟨Equiv.refl _, le_rfl⟩
    · simp [add_comm]; exact ⟨flip, by simp [flip]⟩

private abbrev pos (i j : Bool) : 0 ≤ V i j := by cases i <;> cases j <;> norm_num [V]
private theorem optimal : (∑ i, V i (flip i)) = welfare V := by
  norm_num [two, Fintype.sum_bool, V, flip]

example : let u := fun i : Bool => if i then (3 : ℝ) else 6
    let p := fun j : Bool => if j then (0 : ℝ) else 2
    Split V flip u p ∧ ∀ N v q, Split V N v q → v ≤ u ∧ p ≤ q := by
  intro u p; have hu : (fun i => welfare V - welfare (zeroRow V i)) = u := by
    funext i; cases i <;> norm_num [two, V, zeroRow, u]
  have hp : (fun j => V (flip.symm j) j - u (flip.symm j)) = p := by
    funext j; cases j <;> norm_num [V, flip, u, p]
  rw [← hp, ← hu]; exact row_marginal_prices pos flip optimal

example : let p := fun j : Bool => if j then (3 : ℝ) else 5
    let u := fun i : Bool => if i then (0 : ℝ) else 3
    Split V flip u p ∧ ∀ N v q, Split V N v q → u ≤ v ∧ q ≤ p := by
  intro p u; have hp : (fun j => welfare V - welfare (zeroCol V j)) = p := by
    funext j; cases j <;> norm_num [two, V, zeroCol, zeroRow, Function.swap, p]
  have hu : (fun i => V i (flip i) - p (flip i)) = u := by
    funext i; cases i <;> norm_num [V, flip, u, p]
  rw [← hu, ← hp]; exact column_marginal_prices pos flip optimal

example : let W := zeroRow V true
    let p := fun j : Bool => if j then (0 : ℝ) else 2
    welfare W = 8 ∧ (∑ i, W i (flip i)) = 6 ∧
      Split W (Equiv.refl _) (fun i => if i then 0 else 6) p ∧
      Split W (Equiv.refl _) (fun i => if i then 0 else 8) 0 ∧ (0 : Bool → ℝ) < p := by
  intro W p
  refine ⟨by norm_num [two, W, zeroRow, V], by norm_num [Fintype.sum_bool, W, zeroRow, V, flip],
    ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  any_goals (intro i; cases i <;> norm_num [W, p, zeroRow, V])
  exact lt_of_le_of_ne (fun j => by cases j <;> norm_num [p]) (fun eq => by
    have h := congrFun eq false; norm_num [p] at h)

-- With tied positive entries both original assignments maximize welfare. All of the surplus
-- goes to the buyers at the lowest prices, and to the items at the highest prices.
example (M : Equiv.Perm Bool) :
    let T := fun _ _ : Bool => (4 : ℝ)
    Split T M (fun _ => 4) 0 ∧ Split T M 0 (fun _ => 4) ∧
      (∀ i, welfare T - welfare (zeroRow T i) = 4) ∧
      ∀ j, welfare T - welfare (zeroCol T j) = 4 := by
  intro T
  have base : Split T M (fun _ => 4) 0 := by constructor <;> intros <;> norm_num [T]
  have top : Split T M 0 (fun _ => 4) := by constructor <;> intros <;> norm_num [T]
  refine ⟨base, top, ?_, ?_⟩
  · intro i; cases i <;> norm_num [two, zeroRow, T]
  · intro j; cases j <;> norm_num [two, zeroCol, zeroRow, Function.swap, T]

end MathlibExtTest.GameTheory.Matching.MarginalAssignment
