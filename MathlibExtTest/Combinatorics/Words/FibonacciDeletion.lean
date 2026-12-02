/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Words.BinaryWordDeletion
import MathlibExt.Combinatorics.Words.FibonacciDeletion
import MathlibExt.Combinatorics.Words.FibonacciIccanobiF
import Mathlib.Tactic.IntervalCases

/-!
# Tests for iterated Fibonacci deletion

Deleting the first two occurrences of each letter leaves a word starting with `aabaab`.
The first two relative positions are `2` and `4`, not `3` and `4`.
-/

open MetaMathlibExt

-- Compute the needed input prefix via the independent iccanobiF conjugacy.
private theorem fibWord_six : fibWord 6 =
    [false, true, false, false, true, false, true, false, false, true, false, false, true,
      false, true, false, false, true, false, true, false] := by
  have h := (fibonacci_iccanobiF_conjugate_a 3 (by decide)).1
  have hm : (fibWord 6).map (!·) =
      [true, false, true, true, false, true, false, true, true, false, true, true, false,
        true, false, true, true, false, true, false, true] := by
    apply List.append_cancel_left (as := [true, false])
    exact h.trans (by decide)
  simpa [List.map_map, Function.comp_def] using congrArg (List.map Bool.not) hm

private theorem count_eq_of_agrees {u v : ℕ → Bool} {m : ℕ} {b : Bool}
    (h : ∀ i < m, u i = v i) :
    Nat.count (fun i => u i = b) m = Nat.count (fun i => v i = b) m := by
  rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
  congr 1
  exact Finset.filter_congr fun i hi => by rw [h i (Finset.mem_range.mp hi)]

example : relativePosition (deletion^[2] (fun i => !fibInf i)) 1 = 2 ∧
    relativePosition (deletion^[2] (fun i => !fibInf i)) 2 = 4 := by
  let f : ℕ → Bool := fun i => !fibInf i
  let u : ℕ → Bool := fun i => f (i + 2)
  let w : ℕ → Bool := deletion^[2] f
  have hF (i : ℕ) (hi : i < 10) : f i =
      [true, false, true, true, false, true, false, true, true, false].getD i false := by
    have h := fibInf_agrees 6 i (by rw [fibWord_six]; simp; omega)
    dsimp only [f]
    rw [← h, fibWord_six]
    interval_cases i <;> decide
  have hf₀ : f 0 = true := hF 0 (by decide)
  have hf₁ : f 1 = false := hF 1 (by decide)
  have hu₀ : u 0 = true := hF 2 (by decide)
  have hu₂ : u 2 = false := hF 4 (by decide)
  have hcount : Nat.count (fun i => u i = false) 2 = 0 := by
    rw [count_eq_of_agrees (v := fun _ => true) (by
      intro i hi
      interval_cases i
      · exact hu₀
      · exact hF 3 (by decide))]
    decide
  have hp : letterPosition u false 1 = 2 := by
    have h := Nat.nth_count (p := fun i => u i = false) hu₂
    rw [hcount] at h
    exact (letterPosition_succ u false 0).trans h
  have hhead : deleteFirst u false 0 = true := by
    rw [deleteFirst_apply, hp, ite_eq_left (by decide : (0 : ℕ) < 2)]
    exact hu₀
  have hw (i : ℕ) : w i = if i + 1 < 2 then f (i + 3) else f (i + 4) := by
    dsimp only [w]
    rw [Function.iterate_succ_apply', Function.iterate_one, deletion_of_head_ab hf₀ hf₁]
    change deletion u i = _
    rw [deletion_eq_deleteFirst, deleteFirst_of_head hhead]
    change deleteFirst u false (i + 1) = _
    rw [deleteFirst_apply, hp]
  let expected : ℕ → Bool := fun i => [true, true, false, true, true, false].getD i false
  have hprefix (i : ℕ) (hi : i < 6) : w i = expected i := by
    rw [hw]
    split <;> rw [hF _ (by omega)] <;> interval_cases i <;> first | omega | decide
  have hc (b : Bool) (i : ℕ) (hi : i ≤ 6) :
      Nat.count (fun j => w j = b) i = Nat.count (fun j => expected j = b) i :=
    count_eq_of_agrees fun j hj => hprefix j (by omega)
  constructor
  · apply relativePosition_succ_eq_sub_of_count (k := 0) (i := 0) (j := 2)
      (hprefix 0 (by decide)) (hprefix 2 (by decide))
    · rw [hc _ _ (by decide)]; decide
    · rw [hc _ _ (by decide)]; decide
  · apply relativePosition_succ_eq_sub_of_count (k := 1) (i := 1) (j := 5)
      (hprefix 1 (by decide)) (hprefix 5 (by decide))
    · rw [hc _ _ (by decide)]; decide
    · rw [hc _ _ (by decide)]; decide

example : ∃ N, ∀ n, N < n → relativePosition (deletion^[2] (fun i => !fibInf i)) n = n + 2 :=
  relativePosition_deletion_iterate_fibonacciWord 2
