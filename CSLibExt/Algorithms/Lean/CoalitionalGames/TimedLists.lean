/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Algebra.BigOperators.Group.List.Basic

@[expose] public section

/-!
# Return values and counted events of timed list traversals

Two bookkeeping facts about `TimeM ℕ`, used by the timed algorithms on coalitional games in this
folder: a left fold returns the pure left fold of the returned values, and when the step's
counted events depend only on the list entry, the fold makes the sum of those counts; the same
for `List.mapM`. These carry no cost model of their own: the counted events are the ticks the steps
contain.
-/

namespace Cslib.Algorithms.Lean.CoalitionalGames

open Cslib.Algorithms.Lean

variable {α β : Type*}

/-- **Return value of a timed left fold.** -/
theorem foldlM_ret (f : β → α → TimeM ℕ β) (l : List α) (b : β) :
    (l.foldlM f b).ret = l.foldl (fun b a => (f b a).ret) b := by
  induction l generalizing b with
  | nil => rfl
  | cons a l ih => simp [List.foldlM_cons, ih]

/-- **Counted events of a timed left fold with entry-determined step costs.** If the step on the
entry `a` makes `c a` counted events whatever the accumulator, the fold makes `∑ c a`. -/
theorem foldlM_time (f : β → α → TimeM ℕ β) (c : α → ℕ) (hc : ∀ b a, (f b a).time = c a)
    (l : List α) (b : β) : (l.foldlM f b).time = (l.map c).sum := by
  induction l generalizing b with
  | nil => rfl
  | cons a l ih => simp [List.foldlM_cons, ih, hc]

/-- **Return value of a timed `mapM`.** -/
theorem mapM_ret (f : α → TimeM ℕ β) (l : List α) :
    (l.mapM f).ret = l.map fun a => (f a).ret := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.mapM_cons, ih]

/-- **Counted events of a timed `mapM`.** -/
theorem mapM_time (f : α → TimeM ℕ β) (l : List α) :
    (l.mapM f).time = (l.map fun a => (f a).time).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.mapM_cons, ih]

end Cslib.Algorithms.Lean.CoalitionalGames
