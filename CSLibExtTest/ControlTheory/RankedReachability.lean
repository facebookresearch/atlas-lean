/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ControlTheory.RankedReachability

open ControlTheory

private def adjust : Cslib.FLTS Nat Bool := ⟨fun x u => if u then x - 1 else x + 1⟩
private def inRange (x : Nat) : Prop := x ≤ 4
private def atZero (x : Nat) : Prop := x = 0

private theorem canDescend (x : Nat) (hx : inRange x) (hn : ¬ atZero x) :
    ∃ u, inRange (adjust.tr x u) ∧ adjust.tr x u < x := by
  change x ≤ 4 at hx
  change x ≠ 0 at hn
  refine ⟨true, ?_, ?_⟩
  · change x - 1 ≤ 4
    omega
  · change x - 1 < x
    omega

-- The same action map reaches zero from both starts, within their respective bounds.
example : ∃ action : Nat → Bool,
    (∃ n ≤ 2, trajectory (autonomous (fun x => adjust.tr x (action x))) 2 (fun _ => ()) n = 0) ∧
    (∃ n ≤ 4, trajectory (autonomous (fun x => adjust.tr x (action x))) 4 (fun _ => ()) n = 0) := by
  obtain ⟨action, reaches⟩ :=
    exists_feedback_first_hit_le_rank adjust false inRange atZero id canDescend
  obtain ⟨i, hi, hitI, _, _⟩ := reaches 2 (show (2 : Nat) ≤ 4 from by decide)
  obtain ⟨j, hj, hitJ, _, _⟩ := reaches 4 (show (4 : Nat) ≤ 4 from by decide)
  exact ⟨action, ⟨i, hi, hitI⟩, ⟨j, hj, hitJ⟩⟩

-- An initial hit at rank zero needs no later state to remain in the region.
example : ∃ n ≤ 0, (id n : Nat) = 0 ∧ ∀ j ≤ n, (id j : Nat) = 0 := by
  have progress (n : Nat) (inside : n = 0) (notGoal : n ≠ 0) :
      (id (n + 1) : Nat) = 0 ∧ (0 : Nat) < 0 := (notGoal inside).elim
  obtain ⟨n, bound, goal, region, _⟩ := exists_first_hit_le_rank (fun n : Nat => n)
    (fun x => x = 0) (fun x => x = 0) (fun _ => 0) rfl progress
  exact ⟨n, bound, goal, region⟩
