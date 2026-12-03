/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Languages.TimedIMP.BigStep

/-!
# Regression tests for timed integer-state IMP
-/

namespace Cslib.TimedIMP.Tests

private def stateWithX (n : Int) (name : String) : Int :=
  if name = "x" then n else -7

-- The sum is 2 + (-5) = -3, and multiplying it by -4 gives 12.
example : (AExp.mul (.add (.var "x") (.const (-5))) (.const (-4))).eval (stateWithX 2) = 12 := by
  simp only [AExp.eval_mul, AExp.eval_add, AExp.eval_var, AExp.eval_const, stateWithX]
  decide

-- The floor is -2 in either mixed-sign case and 1 with two negative operands.
-- Division by zero is total, including for a negative numerator.
example (s : String → Int) :
    (AExp.div (.const (-3)) (.const 2)).eval s = -2 ∧
    (AExp.div (.const 3) (.const (-2))).eval s = -2 ∧
    (AExp.div (.const (-3)) (.const (-2))).eval s = 1 ∧
    (AExp.div (.const (-3)) (.const 0)).eval s = 0 := by
  simp only [AExp.eval_div, AExp.eval_const]
  decide

-- Signed comparison, Boolean constants, and both outcomes of conjunction and negation.
example :
    (BExp.and (.lt (.var "y") (.const 0)) (.not (.truth false))).eval (stateWithX 2) = true ∧
    (BExp.and (.truth true) (.not (.lt (.var "y") (.const 0)))).eval (stateWithX 2) = false := by
  simp only [BExp.eval_and, BExp.eval_lt, BExp.eval_not, BExp.eval_truth,
    AExp.eval_var, AExp.eval_const, stateWithX]
  decide

example (s : String → Int) : BigStep (.seq .skip .skip) s 2 s :=
  .seq (.skip s) (.skip s)

-- Only the selected branch runs. Each conditional adds one unit to its branch time.
example (s : String → Int) : BigStep (.ite (.truth true) .skip (.seq .skip .skip)) s 2 s :=
  .iteTrue (by simp) (.skip s)

example (s : String → Int) : BigStep (.ite (.truth false) .skip (.seq .skip .skip)) s 3 s :=
  .iteFalse (by simp) (.seq (.skip s) (.skip s))

-- Inverting an assignment checks its cost, the assigned value, and the untouched variable.
example {p : Nat} {t : String → Int}
    (run : BigStep (.assign "x" (.const (-3))) (stateWithX 0) p t) :
    p = 1 ∧ t "x" = -3 ∧ t "y" = -7 := by
  cases run
  simp [stateWithX]

private def bump : Cmd := .assign "x" (.add (.var "x") (.const 1))

private def belowTwo : BExp := .lt (.var "x") (.const 2)

private theorem bump_update (n : Int) :
    Function.update (stateWithX n) "x"
      ((AExp.add (.var "x") (.const 1)).eval (stateWithX n)) = stateWithX (n + 1) := by
  funext name
  by_cases h : name = "x"
  · subst name
    simp [stateWithX]
  · simp [stateWithX, h]

private theorem bump_step (n : Int) : BigStep bump (stateWithX n) 1 (stateWithX (n + 1)) := by
  rw [← bump_update n]
  exact BigStep.assign _ _ _

private theorem bump_result {n : Int} {p : Nat} {t : String → Int}
    (run : BigStep bump (stateWithX n) p t) : p = 1 ∧ t = stateWithX (n + 1) := by
  unfold bump at run
  cases run
  exact ⟨rfl, bump_update n⟩

-- A loop whose guard is initially false preserves the state and pays one unit, not zero.
private theorem stops_at_two {p : Nat} {t : String → Int}
    (run : BigStep (.while belowTwo bump) (stateWithX 2) p t) :
    p = 1 ∧ t = stateWithX 2 := by
  cases run with
  | whileFalse => exact ⟨rfl, rfl⟩
  | whileTrue guard _ _ => simp [belowTwo, stateWithX] at guard

-- Independently invert the run: no shorter run reaches the final state (or any other state).
example {p : Nat} {t : String → Int}
    (run : BigStep (.while belowTwo bump) (stateWithX 0) p t) : p = 5 ∧ t = stateWithX 2 := by
  cases run with
  | whileFalse guard => simp [belowTwo, stateWithX] at guard
  | whileTrue _ body rest =>
    rcases bump_result body with ⟨rfl, rfl⟩
    cases rest with
    | whileFalse guard => simp [belowTwo, stateWithX] at guard
    | whileTrue _ body rest =>
      rcases bump_result body with ⟨rfl, rfl⟩
      rcases stops_at_two rest with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl⟩

-- Client example: two assignments and three guard evaluations, including the false guard at x = 2.
example : BigStep (.while belowTwo bump) (stateWithX 0) 5 (stateWithX 2) :=
  .whileTrue (by simp [belowTwo, stateWithX]) (bump_step 0)
    (.whileTrue (by simp [belowTwo, stateWithX]) (bump_step 1)
      (.whileFalse (by simp [belowTwo, stateWithX])))

end Cslib.TimedIMP.Tests
