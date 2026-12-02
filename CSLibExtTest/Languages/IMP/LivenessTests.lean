/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Languages.IMP.BigStep
import CSLibExt.Languages.IMP.Liveness
import Mathlib.Data.Set.Insert

/-!
# Tests for IMP liveness

The expected live-before sets are computed by hand. The last examples contrast syntactic liveness
with actual terminating executions from states that differ only at the live identifier.
-/

namespace Cslib.IMP

private theorem occurs_var_iff {v x : Nat} : AExp.Occurs v (.var x) ↔ v = x := by
  constructor
  · intro h
    cases h
    rfl
  · rintro rfl
    exact .var

-- The right conjunct is read syntactically even though the guard is always false.
private def guard : BExp := .and (.truth false) (.eq (.var 2) (.const 0))

private theorem occurs_guard_iff {v : Nat} : BExp.Occurs v guard ↔ v = 2 := by
  constructor
  · intro h
    cases h with
    | andLeft h => cases h
    | andRight h =>
      cases h with
      | eqLeft h => exact occurs_var_iff.mp h
      | eqRight h => cases h
  · rintro rfl
    exact .andRight (.eqLeft .var)

-- Skip preserves both empty and infinite live-out sets.
example : Cmd.skip.liveBefore ∅ = ∅ ∧ Cmd.skip.liveBefore Set.univ = Set.univ := by
  constructor <;> ext v <;> rw [Cmd.mem_liveBefore_skip]

-- x₀ := x₁ kills 0, adds 1, and keeps 2.
example : (Cmd.assign 0 (.var 1)).liveBefore {0, 2} = {1, 2} := by
  ext v
  by_cases h : v = 0 <;> simp [occurs_var_iff, h]

-- x₀ := x₀ reads 0 even with nothing live out.
example : (Cmd.assign 0 (.var 0)).liveBefore ∅ = {0} := by
  ext v
  simp [occurs_var_iff]

-- x₀ := x₁; x₂ := x₀ needs the initial 1, not the initial 0.
example : (Cmd.seq (.assign 0 (.var 1)) (.assign 2 (.var 0))).liveBefore ∅ = {1} := by
  ext v
  simp [occurs_var_iff]

-- Both branches overwrite 0. The then branch still contributes 1, even with a false guard.
example : (Cmd.ite guard (.assign 0 (.var 1)) (.assign 0 (.var 3))).liveBefore {0, 4} =
    {1, 2, 3, 4} := by
  ext v
  by_cases h : v = 0 <;> simp [occurs_var_iff, occurs_guard_iff, h, or_left_comm, or_comm]

-- The loop can skip the body, so the body's write to 0 does not kill 0 at loop entry.
example : (Cmd.while guard (.assign 0 (.var 1))).liveBefore {0, 3} = {0, 1, 2, 3} := by
  ext v
  by_cases h : v = 0 <;> simp [occurs_var_iff, occurs_guard_iff, h, or_left_comm, or_comm]

private def overwriteExample : Cmd := .seq (.assign 0 (.var 1))
  (.seq (.assign 0 (.const 0)) (.assign 1 (.const 1)))

-- Example 10.14: y is read by the first assignment, for any choice of live-out set.
example (X : Set Nat) : 1 ∈ overwriteExample.liveBefore X := by
  rw [overwriteExample, Cmd.mem_liveBefore_seq, Cmd.mem_liveBefore_assign]
  exact Or.inl .var

private theorem overwriteExample_bigStep (s : Nat → Nat) :
    BigStep overwriteExample s (Function.update (Function.update s 0 0) 1 1) := by
  unfold overwriteExample
  refine .seq (middle := Function.update s 0 (s 1)) ?_ (.seq
    (middle := Function.update s 0 0) ?_ ?_)
  · rw [BigStep.assign_iff, AExp.eval_var]
  · rw [BigStep.assign_iff, AExp.eval_const, Function.update_idem]
  · rw [BigStep.assign_iff, AExp.eval_const]

-- Changing the initial y cannot change the final state: both runs finish with x = 0 and y = 1.
example (s : Nat → Nat) (newY : Nat) :
    ∃ t, BigStep overwriteExample s t ∧ BigStep overwriteExample (Function.update s 1 newY) t := by
  refine ⟨_, overwriteExample_bigStep s, ?_⟩
  have h : Function.update (Function.update (Function.update s 1 newY) 0 0) 1 1 =
      Function.update (Function.update s 0 0) 1 1 := by
    funext v
    by_cases hy : v = 1
    · subst v
      simp
    · by_cases hx : v = 0
      · subst v
        simp
      · simp only [Function.update_of_ne hy, Function.update_of_ne hx]
  rw [← h]
  exact overwriteExample_bigStep _

end Cslib.IMP
