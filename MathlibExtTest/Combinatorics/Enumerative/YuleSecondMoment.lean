/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.YuleSecondMoment
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Four-leaf Yule trees and the second moment of the Colless index -/

namespace MathlibExtTest.Combinatorics.Enumerative.YuleSecondMoment

open MathlibExt.Biology.Phylogenetics.TreeCount WantedExt.Biology.YuleSecondMomentWanted Finset

private def labels : Finset ℕ := {1, 2, 3, 4}
private def balancedDrawing : PlaneTree.On labels :=
  ⟨.node (.node (.leaf 1) (.leaf 2)) (.node (.leaf 3) (.leaf 4)), by decide⟩
private def combDrawing : PlaneTree.On labels :=
  ⟨.node (.leaf 1) (.node (.leaf 2) (.node (.leaf 3) (.leaf 4))), by decide⟩
private def balanced : RootedBinaryTree labels := ⟦balancedDrawing⟧
private def comb : RootedBinaryTree labels := ⟦combDrawing⟧

-- A specific balanced labeled tree has twice the mass of a specific comb. This checks the
-- concrete product, not merely the normalization of an abstract distribution.
example : yuleLaw labels balanced = 1 / 9 ∧ yuleLaw labels comb = 1 / 18 := by
  have eval {X : Finset ℕ} (p : PlaneTree.On X) : yuleLaw X ⟦p⟧ =
      (2 : ℝ) ^ (X.card - 1) / X.card.factorial *
        ((internalLeafCounts p.val).map (fun k : ℕ ↦ 1 / ((k : ℝ) - 1))).prod := rfl
  unfold balanced comb
  rw [eval balancedDrawing, eval combDrawing]
  norm_num [balancedDrawing, combDrawing, labels, internalLeafCounts,
    PlaneTree.leaves, Nat.factorial]

private def C : TreeIndex := fun _ t ↦ (t.collessIndex : ℝ)
private def toll (a b : ℕ) : ℝ := Nat.dist a b
private lemma recursive : IsRecursive C toll := by
  refine ⟨fun X e t ↦ ?_, fun a b ↦ ?_, fun X Y _ _ h l r ↦ ?_⟩
  · simp [C]
  · simp [toll, Nat.dist_comm]
  · simp [C, toll]

private lemma small_shape (p : PlaneTree ℕ) (h : p.leaves.card ≤ 3) :
    p.collessIndex = if p.leaves.card = 3 then 1 else 0 := by
  induction p with
  | leaf a => simp [PlaneTree.leaves]
  | node l r hl hr =>
    have pos (s : PlaneTree ℕ) : 0 < s.leaves.card := Nat.pos_of_ne_zero <| by
      simpa only [ne_eq, Multiset.card_eq_zero] using s.leaves_ne_zero
    simp only [PlaneTree.leaves, Multiset.card_add] at h ⊢
    obtain hl | hl := (show l.leaves.card = 1 ∨ l.leaves.card = 2 by
      have := pos l; have := pos r; omega)
      <;> obtain hr | hr := (show r.leaves.card = 1 ∨ r.leaves.card = 2 by have := pos r; omega)
      <;> simp_all [PlaneTree.collessIndex_node, Nat.dist]

private lemma small_moment (n j : ℕ) (hn : 1 ≤ n) (hn' : n ≤ 3) :
    yuleMoment C j n = (if n = 3 then (1 : ℝ) else 0) ^ j := by
  classical
  let X := Icc 1 n
  have hx : X.Nonempty := nonempty_Icc.mpr hn
  have card : X.card = n := by simp [X, Nat.card_Icc]
  have val (t : RootedBinaryTree X) : C X t = if n = 3 then (1 : ℝ) else 0 := by
    induction t using Quotient.ind with | _ p =>
    change (p.val.collessIndex : ℝ) = _
    have size : p.val.leaves.card = n := by rw [p.property]; exact card
    rw [small_shape p.val (by omega), size]; split_ifs <;> norm_num
  change (if X.Nonempty then _ else _) = _
  rw [ite_eq_left hx]
  change (∑' t : RootedBinaryTree X, yuleLaw X t * C X t ^ j) = _
  simp_rw [val]
  rw [tsum_mul_right, (yule_secondMoment_recursion.1 X hx).2, one_mul]

-- On four labels, balanced trees have Colless index 0 and combs have index 3. Both recursion
-- clauses give the same second moment, 6. In particular, the first-order formula is tested
-- with nonzero mean increment and nonconstant toll, not just the zero statistic.
example : yuleMoment C 2 4 = 6 := by
  have h := (yule_secondMoment_recursion.2.2 C toll recursive 4 (by decide)).1
  norm_num [Finset.sum_Icc_succ_top, toll, Nat.dist, small_moment] at h
  exact h

example : yuleMoment C 2 4 = 6 := by
  have h := (yule_secondMoment_recursion.2.2 C toll recursive 4 (by decide)).2
    (by norm_num [small_moment])
  norm_num [Finset.sum_Icc_succ_top, toll, Nat.dist, epsilon, meanIncrement, small_moment] at h
  exact h

-- The first (sum) recursion does not require the singleton mean to vanish. For the constant
-- index one, the recursive toll is minus one; imposing zero singleton mean would exclude it.
private def oneIndex : TreeIndex := fun _ _ ↦ 1
private lemma one_recursive : IsRecursive oneIndex (fun _ _ ↦ -1) :=
  ⟨fun _ _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ _ _ _ _ _ ↦ by norm_num [oneIndex]⟩

example : yuleMoment oneIndex 1 1 = 1 ∧ yuleMoment oneIndex 2 2 = 1 := by
  have one (j : ℕ) : yuleMoment oneIndex j 1 = 1 := by
    let X := Icc 1 1
    have hx : X.Nonempty := nonempty_Icc.mpr le_rfl
    change (if X.Nonempty then _ else 0) = 1
    simpa [hx, oneIndex] using (yule_secondMoment_recursion.1 X hx).2
  have h := (yule_secondMoment_recursion.2.2 oneIndex (fun _ _ ↦ -1) one_recursive 2 (by decide)).1
  exact ⟨one 1, by norm_num [one] at h; exact h⟩

end MathlibExtTest.Combinatorics.Enumerative.YuleSecondMoment
