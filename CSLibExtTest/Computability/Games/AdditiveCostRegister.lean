/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Computability.Games.AdditiveCostRegister
import Mathlib.Data.Fintype.EquivFin

namespace Cslib.Games.AdditiveCostRegister

private def swapMachine : Machine Bool Unit Bool ℤ where
  start := false
  next q _ := !q
  update q _ r :=
    if q then (!r, if r then 10 else 1) else (r, if r then -2 else 3)
  output q := if q then none else some (false, -1)
  hasOutput := ⟨false, by decide +kernel⟩

-- Once through the two transitions, both copies must see the old registers `(3, -2)`.
example : (swapMachine.step (swapMachine.step swapMachine.initial ()) ()).value false = -1 :=
  by decide +kernel

example : (swapMachine.step (swapMachine.step swapMachine.initial ()) ()).value true = 13 :=
  by decide +kernel

example : swapMachine.eval [()] = none := by decide +kernel
example : swapMachine.eval [(), ()] = some (-2) := by decide +kernel

private def oneStep : Game Bool Bool Unit ℕ where
  start := false
  edge q a q' := q = false ∧ a = true ∧ q' = true
  update _ _ := ((), 2)
  output q := if q then some ((), 1) else none

private def act : Strategy Bool Bool := fun _ _ => true

private def finish : Config Bool Unit ℕ := ⟨true, fun _ => 2⟩

private theorem firstTarget (run : ℕ → Config Bool Unit ℕ) (h₀ : run 0 = oneStep.initial)
    (h : oneStep.ChosenStep act run 0 (run 1)) : oneStep.IsTarget (run 1) 3 := by
  change oneStep.Step (run 0) true (run 1) at h
  rw [h₀] at h
  obtain ⟨he, hv⟩ := h
  have hs : (run 1).state = true := he.2.2
  have hu : (run 1).value () = 2 := congrFun hv ()
  refine ⟨((), 1), ?_, ?_⟩
  · change (if (run 1).state then some ((), 1) else none) = some ((), 1)
    simp [hs]
  · change (run 1).value () + 1 ≤ 3
    simp [hu]

-- The output offset matters: the accepting state is reached with register 2, but costs 3.
example : oneStep.HasWinningStrategy 3 := by
  refine ⟨act, ?_, ?_⟩
  · intro run h₀ h
    exact ⟨1, firstTarget run h₀ (h 0)⟩
  · intro run n h₀ h hdead
    cases n with
    | zero =>
      exfalso
      apply hdead
      refine ⟨finish, ?_⟩
      change oneStep.Step (run 0) true finish
      rw [h₀]
      exact ⟨⟨rfl, rfl, rfl⟩, rfl⟩
    | succ n =>
      exact ⟨1, Nat.succ_le_succ (Nat.zero_le n), firstTarget run h₀ (h 0 (Nat.zero_lt_succ n))⟩

private def stopped : ℕ → Config Bool Unit ℕ
  | 0 => oneStep.initial
  | _ + 1 => finish

example : ¬ oneStep.WinsWithBudget act oneStep.initial 2 := by
  intro hw
  have hf : oneStep.FollowsThrough act stopped 1 := by
    intro i hi
    have hi' : i = 0 := by omega
    subst i
    exact ⟨⟨rfl, rfl, rfl⟩, rfl⟩
  have hdead : ¬ ∃ dest, oneStep.ChosenStep act stopped 1 dest := by
    rintro ⟨_, he, _⟩
    exact (by decide : true ≠ false) he.1
  obtain ⟨i, hi, op, ho, hb⟩ := hw.2 stopped 1 rfl hf hdead
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · cases ho
  · change some ((), 1) = some op at ho
    cases ho
    exact (by decide : ¬ (3 : ℕ) ≤ 2) hb

-- Choosing a disabled symbol is a finite maximal losing play, even at a large budget.
example (budget : ℕ) : ¬ oneStep.WinsWithBudget (fun _ _ => false) oneStep.initial budget := by
  intro hw
  obtain ⟨i, hi, op, ho, _⟩ := hw.2 (fun _ => oneStep.initial) 0 rfl
    (fun j hj => (Nat.not_lt_zero j hj).elim) (by
      rintro ⟨_, he, _⟩
      exact Bool.false_ne_true he.2.1)
  cases ho

-- This trace isolates the strategy's observation: it sees earlier states in order, then the
-- current state separately. The choice does not depend on the register values of earlier states.
private def observe (history : List Bool) (q : Bool) : Bool :=
  (history == [true, false]) && !q

example (pastValue : Unit → ℕ) :
    oneStep.ChosenStep observe
      (fun i => if i = 0 then ⟨true, pastValue⟩ else oneStep.initial) 2 finish :=
  ⟨⟨rfl, rfl, rfl⟩, rfl⟩

private def branch : Game Bool Unit Unit ℕ where
  start := false
  edge q _ _ := q = false
  update _ _ := ((), 0)
  output q := if q then some ((), 0) else none

-- The environment can choose the accepting successor under the sole symbol.
example : ∃ c, branch.Step branch.initial () c ∧ branch.IsTarget c 0 := by
  refine ⟨⟨true, fun _ => 0⟩, ⟨rfl, rfl⟩, ((), 0), rfl, Nat.le_refl 0⟩

-- But a perpetual nonaccepting branch under the same symbol defeats every strategy.
example : ¬ branch.HasWinningStrategy 0 := by
  rintro ⟨s, hw⟩
  obtain ⟨_, _, ho, _⟩ := hw.1 (fun _ => branch.initial) rfl (fun _ => ⟨rfl, rfl⟩)
  cases ho

end Cslib.Games.AdditiveCostRegister
