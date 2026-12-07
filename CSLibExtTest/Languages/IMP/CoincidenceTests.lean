/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Languages.IMP.Coincidence

/-!
# Tests for IMP expression coincidence

Check values using the public evaluation lemmas, independently of the coincidence theorem.
The final example uses the theorem with states that differ off the variables in the expressions.
-/

namespace Cslib.IMP

private def s₁ : Nat → Nat
  | 0 => 2
  | 1 => 5
  | _ => 0

private def s₂ : Nat → Nat
  | 0 => 2
  | 1 => 5
  | _ => 11

private def swapped : Nat → Nat
  | 0 => 5
  | 1 => 2
  | _ => 11

private def arith : AExp := .add (.mul (.var 0) (.var 1)) (.sub (.var 0) (.const 7))

private def guard : BExp := .and (.eq arith (.const 10)) (.not (.le (.var 1) (.var 0)))

private theorem arith_eval (s : Nat → Nat) : arith.eval s = s 0 * s 1 + (s 0 - 7) := by
  simp only [arith, AExp.eval_add, AExp.eval_mul, AExp.eval_sub, AExp.eval_var, AExp.eval_const]

private theorem guard_eval_true_iff (s : Nat → Nat) :
    guard.eval s = true ↔ arith.eval s = 10 ∧ ¬ s 1 ≤ s 0 := by
  simp only [guard, BExp.eval_and_eq_true, BExp.eval_eq_eq_true, BExp.eval_not_eq_true,
    Bool.eq_false_iff, ne_eq, BExp.eval_le_eq_true, AExp.eval_const, AExp.eval_var]

-- Both states give 2 * 5 + max(2 - 7, 0) = 10, despite differing at variable 2.
example : arith.eval s₁ = 10 ∧ arith.eval s₂ = 10 ∧ s₁ 2 ≠ s₂ 2 := by
  simp only [arith_eval]
  decide

-- The equality test succeeds and the order test fails in both states.
example : guard.eval s₁ = true ∧ guard.eval s₂ = true := by
  simp only [guard_eval_true_iff, arith_eval]
  decide

-- Swapping the two read variables preserves the arithmetic value 10 but makes the order test true.
example : arith.eval swapped = 10 ∧ guard.eval swapped = false := by
  simp only [Bool.eq_false_iff, ne_eq, guard_eval_true_iff, arith_eval]
  decide

-- Closed expressions need no agreement at all, even between the all-zero and all-one states.
example : (AExp.sub (.const 2) (.const 7)).eval (fun _ => 0) = 0 ∧
    (AExp.sub (.const 2) (.const 7)).eval (fun _ => 1) = 0 ∧
    (BExp.truth false).eval (fun _ => 0) = false ∧
    (BExp.truth false).eval (fun _ => 1) = false := by
  simp only [AExp.eval_sub, AExp.eval_const, BExp.eval_truth]
  decide

-- Occurrence is syntactic: even the right side of a false conjunction contributes variables.
example : AExp.Occurs 1 arith ∧ BExp.Occurs 1 (.and (.truth false) guard) :=
  ⟨.addLeft (.mulRight .var), .andRight (.andRight (.not (.leLeft .var)))⟩

private theorem agree_on_arith {x : Nat} (h : AExp.Occurs x arith) : s₁ x = s₂ x := by
  cases h with
  | addLeft h =>
    cases h with
    | mulLeft h => cases h; rfl
    | mulRight h => cases h; rfl
  | addRight h =>
    cases h with
    | subLeft h => cases h; rfl
    | subRight h => cases h

private theorem agree_on_guard {x : Nat} (h : BExp.Occurs x guard) : s₁ x = s₂ x := by
  cases h with
  | andLeft h =>
    cases h with
    | eqLeft h => exact agree_on_arith h
    | eqRight h => cases h
  | andRight h =>
    cases h with
    | not h =>
      cases h with
      | leLeft h => cases h; rfl
      | leRight h => cases h; rfl

example : arith.eval s₁ = arith.eval s₂ ∧ guard.eval s₁ = guard.eval s₂ := by
  obtain ⟨ha, hb⟩ := eval_coincidence s₁ s₂
  exact ⟨ha arith (fun _ => agree_on_arith), hb guard (fun _ => agree_on_guard)⟩

end Cslib.IMP
