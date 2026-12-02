/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Languages.IMP.ProbabilisticProgramRuntime
import CSLibExt.Languages.IMP.Syntax

/-! Regression checks for the syntax and run-time model of probabilistic IMP. -/

namespace Cslib.IMP.ProbabilisticProgram

open scoped ENNReal

private abbrev Program := ProbabilisticProgram Bool Nat

private def state (x : Bool) : Nat := cond x 7 3

private noncomputable def coin : PMF Bool :=
  PMF.ofFintype (fun _ => (2 : ℝ≥0∞)⁻¹) (by
    rw [Fintype.sum_bool, ← two_mul]
    exact ENNReal.mul_inv_cancel (by simp) (by simp))

private theorem coin_map_apply {α : Type*} (f : Bool → α) (h : f true ≠ f false) :
    (coin.map f) (f true) = (2 : ℝ≥0∞)⁻¹ ∧
    (coin.map f) (f false) = (2 : ℝ≥0∞)⁻¹ := by
  classical
  simp [PMF.map_apply, tsum_fintype, coin, h, Ne.symm h]

-- Empty and skip continue alike, but only skip costs time. Halt discards even a nonempty stack.
example : (empty : Program).step state [.skip] = (0, [PMF.pure (some (state, [.skip]))]) :=
  step_empty _ _

example : (skip : Program).step state [] = (1, [PMF.pure (some (state, []))]) :=
  step_skip _ _

example : (halt : Program).step state [.skip] = (0, [PMF.pure none]) :=
  step_halt _ _

example : (seq halt empty : Program).step state [.skip] =
    (0, [PMF.pure (some (state, [.halt, .empty, .skip]))]) :=
  step_seq _ _ _ _

-- Demonic choice gives two separately selectable point masses, not one fair coin.
example : (choice halt skip : Program).step state [.empty] =
    (0, [PMF.pure (some (state, [.halt, .empty])), PMF.pure (some (state, [.skip, .empty]))]) :=
  step_choice _ _ _ _

-- Sampling reads the old state; updating `true` leaves the other variable unchanged.
example : (assign true (fun σ => PMF.pure (σ false + 2)) : Program).step state [.skip] =
    (1, [PMF.pure (some ((fun x => cond x 5 3), [.skip]))]) := by
  have h : Function.update state true 5 = (fun x => cond x 5 3) := by
    funext x
    cases x <;> simp [state]
  rw [step_assign, PMF.pure_map]
  have hval : state false + 2 = 5 := rfl
  rw [hval, h]

example :
    let c : ProbabilisticProgram Bool Bool := assign true (fun _ => coin)
    let result := c.step (fun _ => true) []
    let p := result.2[0]?.getD (PMF.pure none)
    result.1 = 1 ∧ result.2.length = 1 ∧
      p (some ((fun _ => true), [])) = (2 : ℝ≥0∞)⁻¹ ∧
      p (some (not, [])) = (2 : ℝ≥0∞)⁻¹ := by
  have htrue : Function.update (fun _ : Bool => true) true true = fun _ => true := by
    funext x
    cases x <;> simp
  have hfalse : Function.update (fun _ : Bool => true) true false = not := by
    funext x
    cases x <;> simp
  let constant : Bool → Bool := fun _ => true
  let after : Bool → Bool := not
  let outcome (s : Bool → Bool) := some (s, ([] : List (ProbabilisticProgram Bool Bool)))
  have h : outcome constant ≠ outcome after := by
    intro heq
    have hs := congrArg (fun z => (z.map fun s => s.1 true).getD false) heq
    cases hs
  have hp := coin_map_apply
    (fun b => outcome (Function.update (fun _ : Bool => true) true b))
    (by simpa only [htrue, hfalse] using h)
  simpa [-PMF.map_apply, outcome, htrue, hfalse] using hp

-- A genuinely probabilistic guard puts half the mass on each distinct branch.
example :
    let result := (ite (fun _ => coin) skip halt : Program).step state []
    let p := result.2[0]?.getD (PMF.pure none)
    result.1 = 1 ∧ result.2.length = 1 ∧
      p (some (state, [.skip])) = (2 : ℝ≥0∞)⁻¹ ∧
      p (some (state, [.halt])) = (2 : ℝ≥0∞)⁻¹ := by
  have h : some (state, [(skip : Program)]) ≠ some (state, [halt]) := by
    intro h
    cases h
  simpa [-PMF.map_apply] using coin_map_apply
    (fun b => some (state, [cond b (skip : Program) halt])) h

-- Deterministic guards distinguish the branch order, which the fair coin alone cannot do.
example : (ite (fun _ => PMF.pure true) skip halt : Program).step state [] =
    (1, [PMF.pure (some (state, [.skip]))]) := by
  simp [PMF.pure_map]

example : (ite (fun _ => PMF.pure false) skip halt : Program).step state [] =
    (1, [PMF.pure (some (state, [.halt]))]) := by
  simp [PMF.pure_map]

-- Coincident target configurations receive both outcomes' mass.
example : (ite (fun _ => coin) skip skip : Program).step state [] =
    (1, [PMF.pure (some (state, [.skip]))]) := by
  rw [step_ite]
  have h : (fun b : Bool => some (state, [cond b (skip : Program) skip])) =
      Function.const Bool (some (state, [skip])) := by
    funext b
    cases b <;> rfl
  rw [h, PMF.map_const]

-- An exit still spends one time unit; entering retains the loop and the original continuation.
example : («while» (fun _ => PMF.pure false) skip : Program).step state [] =
    (1, [PMF.pure (some (state, []))]) := by
  simp [PMF.pure_map]

example : («while» (fun s => PMF.pure (s true == 7)) skip : Program).step state [.halt] =
    (1, [PMF.pure (some (state, [skip, .while (fun s => PMF.pure (s true == 7)) skip, halt]))]) := by
  simp [PMF.pure_map, state]

example : (seq («while» (fun _ => coin) (assign true (fun σ => PMF.pure (σ false))))
    (ite (fun _ => coin) empty (seq skip halt)) : Program).IsFullyProbabilistic := by
  simp

-- A choice is syntactically present even in an unreachable branch and with equal operands.
example : ¬ (seq skip («while» (fun _ => PMF.pure false)
    (ite (fun _ => PMF.pure true) empty (choice halt halt))) : Program).IsFullyProbabilistic := by
  simp

example : ¬ (seq (choice skip empty) halt : Program).IsFullyProbabilistic := by
  simp

example : ¬ (ite (fun _ => PMF.pure false) (choice skip empty) halt : Program).IsFullyProbabilistic := by
  simp

-- A client can lift an ordinary IMP expression directly, without a second expression language.
example :
    (assign 0 (fun σ => PMF.pure ((AExp.var 1).eval σ)) : ProbabilisticProgram Nat Nat).step id [] =
      (1, [PMF.pure (some (Function.update id 0 1, []))]) := by
  simp [PMF.pure_map]

end Cslib.IMP.ProbabilisticProgram
