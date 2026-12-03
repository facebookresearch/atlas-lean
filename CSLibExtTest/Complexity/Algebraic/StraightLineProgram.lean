/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Algebraic.StraightLineProgram
public import Mathlib.Algebra.Ring.Int.Defs
public import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests for straight-line programs

A program with no steps, a program whose gate reads only constants, a size-indexed family of
repeated squarings (zero to three steps), and a commutator over a noncommutative ring of
matrices. Circuit values are read through `evaluate_toCircuit`, since circuit evaluation is
defined by well-founded recursion.
-/

set_option autoImplicit false

namespace Cslib.Complexity.Algebraic

@[expose] public section

namespace StraightLineProgram

/-- No steps: output 0 is the constant 7 and output 1 passes input 1 through. -/
private def noSteps : StraightLineProgram ℤ (Fin 2) (Fin 2) 0 :=
  .ret fun b => if b = 0 then .constant 7 else .input 1

example : noSteps.length = 0 := rfl

example : noSteps.toCircuit.size = 0 := by rw [size_toCircuit]; rfl

example : (noSteps.run ![4, 5] Fin.elim0).ret = ![7, 5] := by
  funext b
  fin_cases b <;> rfl

example : noSteps.toCircuit.evaluate ![4, 5] 1 = 5 := by
  rw [evaluate_toCircuit]
  rfl

example : (noSteps.run ![4, 5] Fin.elim0).time = 0 := rfl

/-- No inputs and no outputs: one step multiplying two constants. -/
private def constStep : StraightLineProgram ℤ Empty Empty 0 :=
  .step (.mul (.constant 2) (.constant 3)) (.ret fun b => b.elim)

example : constStep.length = 1 ∧ constStep.mulCount = 1 ∧ constStep.addSubCount = 0 :=
  ⟨rfl, rfl, rfl⟩

example : constStep.toCircuit.size = 1 := by rw [size_toCircuit]; rfl

/-- One step multiplying two constants; the output is that step. -/
private def sixProgram : StraightLineProgram ℤ (Fin 1) Unit 0 :=
  .step (.mul (.constant 2) (.constant 3)) (.ret fun _ => .node 0)

example : sixProgram.toCircuit.evaluate ![10] () = 6 := by
  rw [evaluate_toCircuit]
  rfl

/-- `(x₀ - x₁) * x₀`: a subtraction of two inputs, then a product of that step with an input. -/
private def diffTimes : StraightLineProgram ℤ (Fin 2) Unit 0 :=
  .step (.sub (.input 0) (.input 1)) <|
  .step (.mul (.node 0) (.input 0)) <|
  .ret fun _ => .node 1

example : (diffTimes.run ![5, 2] Fin.elim0).ret () = 15 := rfl

/-- The compiled circuit, gate by gate, without the evaluation theorems: this pins the compiler's
definitions. -/
example : diffTimes.toCircuit.size = 2 := rfl

example : diffTimes.toCircuit.gate ⟨0, by decide⟩ = .sub (.input 0) (.input 1) := rfl

example : diffTimes.toCircuit.gate ⟨1, by decide⟩ = .mul (.node 0) (.input 0) := rfl

example : diffTimes.toCircuit.output () = .node ⟨1, by decide⟩ := rfl

example : diffTimes.toCircuit.evaluate ![5, 2] () = 15 := by
  rw [evaluate_toCircuit]
  rfl

/-- `x₀ + x₁`: one addition. -/
private def sumProgram : StraightLineProgram ℤ (Fin 2) Unit 0 :=
  .step (.add (.input 0) (.input 1)) (.ret fun _ => .node 0)

example : sumProgram.mulCount = 0 ∧ sumProgram.addSubCount = 1 := ⟨rfl, rfl⟩

example : (sumProgram.run ![3, 4] Fin.elim0).ret () = 7 := rfl

/-- Repeated squaring: `k` steps, each squaring the previous value, starting from the operand
`a`. The family is built by recursion on the size `k`. -/
private def squarings : (k n : ℕ) → ArithmeticOperand ℤ Unit n → StraightLineProgram ℤ Unit Unit n
  | 0, _, a => .ret fun _ => a
  | k + 1, n, a => .step (.mul a a) (squarings k (n + 1) (.node (Fin.last n)))

private theorem length_squarings (k n : ℕ) (a : ArithmeticOperand ℤ Unit n) :
    (squarings k n a).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp only [squarings, length, ih]

example : (squarings 0 0 (.input ())).toCircuit.size = 0 := by
  rw [size_toCircuit, length_squarings]

example : (squarings 3 0 (.input ())).toCircuit.size = 3 := by
  rw [size_toCircuit, length_squarings]

example : ((squarings 0 0 (.input ())).run (fun _ => 3) Fin.elim0).ret () = 3 := rfl

example : ((squarings 1 0 (.input ())).run (fun _ => 3) Fin.elim0).ret () = 9 := rfl

example : ((squarings 2 0 (.input ())).run (fun _ => 3) Fin.elim0).ret () = 81 := rfl

example : ((squarings 2 0 (.input ())).run (fun _ => 3) Fin.elim0).time = 2 := rfl

example : (squarings 3 0 (.input ())).toCircuit.evaluate (fun _ => 3) () = 6561 := by
  rw [evaluate_toCircuit]
  rfl

example : ((squarings 3 0 (.input ())).run (fun _ => 3) Fin.elim0).time = 3 := by
  rw [time_run, length_squarings]

/-- The commutator `a * b - b * a`: two multiplications, then a subtraction of the two step
results. -/
private def commutator (R : Type) : StraightLineProgram R (Fin 2) Unit 0 :=
  .step (.mul (.input 0) (.input 1)) <|
  .step (.mul (.input 1) (.input 0)) <|
  .step (.sub (.node 0) (.node 1)) <|
  .ret fun _ => .node 2

example : (commutator ℤ).mulCount = 2 ∧ (commutator ℤ).addSubCount = 1 := ⟨rfl, rfl⟩

/-- Over integer matrices the commutator of two matrix units is nonzero. -/
example :
    (commutator (Matrix (Fin 2) (Fin 2) ℤ)).toCircuit.evaluate
      ![!![0, 1; 0, 0], !![0, 0; 1, 0]] () = !![1, 0; 0, -1] := by
  rw [evaluate_toCircuit]
  change !![0, 1; 0, 0] * !![0, 0; 1, 0] - !![0, 0; 1, 0] * !![0, 1; 0, 0] = _
  decide

/-- The run's tick count does not depend on the input. -/
example (x y : Fin 2 → ℤ) :
    ((commutator ℤ).run x Fin.elim0).time = ((commutator ℤ).run y Fin.elim0).time := by
  rw [time_run, time_run]

end StraightLineProgram

end

end Cslib.Complexity.Algebraic
