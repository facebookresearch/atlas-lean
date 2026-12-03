/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DynamicProgramming.AlignmentBridges
public import Mathlib.Data.List.OfFn

/-!
# One edit between equal-length words

A unit-cost insertion or deletion cannot transform one word into another of the same length
without a second edit. We characterize the radius-one relation of the tabulated Levenshtein
algorithm by agreement away from at most one coordinate.
-/

public section

namespace Cslib.Algorithms.Lean

private theorem cons_le_one_iff {α : Type*} [DecidableEq α] (a b : α) (xs ys : List α)
    (hlen : xs.length = ys.length) :
    (editDistance (a :: xs) (b :: ys)).ret.distance ≤ 1 ↔
      (a = b ∧ (editDistance xs ys).ret.distance ≤ 1) ∨ xs = ys := by
  have h₁ := editDistance_distance_eq_neg_nwScore (a :: xs) (b :: ys)
  rw [nwScore_eq] at h₁
  have h₂ := editDistance_distance_eq_neg_nwScore xs ys
  have h₃ := editDistance_distance_eq_neg_nwScore xs (b :: ys)
  have h₄ := editDistance_distance_eq_neg_nwScore (a :: xs) ys
  have hx : xs ≠ b :: ys := fun h ↦ by simpa [hlen] using congrArg List.length h
  have hy : a :: xs ≠ ys := fun h ↦ by simpa [hlen] using congrArg List.length h
  have h₅ := mt (editDistance_eq_zero_iff xs (b :: ys)).mp hx
  have h₆ := mt (editDistance_eq_zero_iff (a :: xs) ys).mp hy
  rw [← editDistance_eq_zero_iff xs ys]
  by_cases hab : a = b
  · subst b
    simp only [beq_self_eq_true, ite_true, add_zero, true_and] at h₁ ⊢
    omega
  · simp only [beq_iff_eq, hab, ite_false, false_and, false_or] at h₁ h₂ h₃ h₄ ⊢
    omega

/-- Fixed-length words have Levenshtein distance at most one exactly when the set of
coordinates on which they differ has at most one element. This also holds at length zero. -/
theorem editDistance_ofFn_le_one_iff {α : Type*} [DecidableEq α] {n : ℕ}
    (x y : Fin n → α) :
    (editDistance (List.ofFn x) (List.ofFn y)).ret.distance ≤ 1 ↔
      {i | x i ≠ y i}.Subsingleton := by
  induction n with
  | zero => simp [Set.Subsingleton, editDistance_nil_left]
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ, cons_le_one_iff _ _ _ _ (by simp), ih, List.ofFn_inj]
    simp only [Set.Subsingleton, Set.mem_ofPred_eq, funext_iff, Fin.forall_fin_succ,
      Fin.succ_inj, Fin.succ_ne_zero]
    grind

end Cslib.Algorithms.Lean
