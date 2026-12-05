/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.Matching.ResponsiveChoice
public import MathlibExt.GameTheory.Matching.StableMechanism
public import Mathlib.Data.Fintype.Option

/-! A program with two places and four offers ranks B,A,C above a vacancy and D below it.
A top-quota choice need not preserve every choice when its menu grows. -/
@[expose] public section

namespace MatchingMarketsChoice
open MathlibExt.GameTheory.Matching.CollegeAdmissions
open MathlibExt.GameTheory.Matching.StableMechanism (rankOrder)
abbrev p := rankOrder (fun x : Option (Fin 4) => x.elim 3 ![1,0,2,4]) (by decide)
abbrev small : Finset (Fin 4) := {0,2,3}
abbrev large : Finset (Fin 4) := {0,1,2,3}

private theorem filter_eq (s : Finset (Fin 4)) (a : Fin 4) :
    (s.filter fun r => (p.lt (some r) (some a))) = s.filter (fun r =>
      (![1,0,2,4] r : ℕ) < ![1,0,2,4] a) := by
  classical
  ext r
  simp only [Finset.mem_filter]
  rfl

private theorem spec (s : Finset (Fin 4)) (q : ℕ) (a : Fin 4) : a ∈ responsiveChoice p q s ↔
    a ∈ s ∧ (![1,0,2,4] a : ℕ) < 3 ∧
    (s.filter (fun r => (![1,0,2,4] r : ℕ) < ![1,0,2,4] a)).card < q := by
  classical
  rw [mem_responsiveChoice]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  apply Iff.of_eq
  apply congrArg (fun ts : Finset (Fin 4) => ts.card < q)
  ext r
  simp only [Finset.mem_filter]
  rfl

theorem small_choice : responsiveChoice p 2 small = {0,2} := by
  ext a; rw [spec]; revert a; decide +kernel

theorem large_choice : responsiveChoice p 2 large = {0,1} := by
  ext a; rw [spec]; revert a; decide +kernel

theorem chosen_not_monotone : ¬ Monotone (responsiveChoice p 2) := by
  intro h
  have sub := h (by decide : small ⊆ large)
  rw [small_choice, large_choice] at sub
  exact (by decide : ¬ ({0,2} : Finset (Fin 4)) ⊆ {0,1}) sub

theorem zero_choice : responsiveChoice p 0 large = ∅ := by ext a; rw [spec]; simp

theorem rejected_removal : responsiveChoice p 2 (large.erase 3) = responsiveChoice p 2 large := by
  apply responsiveChoice_irc _ _ _ (Finset.erase_subset _ _)
  rw [large_choice]; decide

#print axioms small_choice
#print axioms large_choice
#print axioms chosen_not_monotone
#print axioms rejected_removal
end MatchingMarketsChoice
