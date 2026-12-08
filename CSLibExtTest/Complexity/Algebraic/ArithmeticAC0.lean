/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.Algebraic.ArithmeticAC0
import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests for symbolic and piecewise arithmetic circuits -/

namespace CSLibExtTest.Complexity.Algebraic

open Cslib.Complexity.Algebraic

private def selectRat : List ℚ → Option ℚ := some ∘ UnboundedArithmeticGate.firstNonzero

/-- Selection skips zero and preserves the incoming wire order. -/
example : UnboundedArithmeticGate.firstNonzero ([0, 2, 7] : List ℚ) = 2 ∧
    UnboundedArithmeticGate.firstNonzero ([0, 0] : List ℚ) = 0 := by decide

/-- There are three input wires to the select gate and two to the quotient gate. -/
private def safeQuotient : UnboundedArithmeticCircuit ℚ Unit Unit where
  gateCount := 2
  gate i := if h : i.val = 0 then
    .select (.constant 0) [.input (), .constant 1]
  else .div (.input ()) (.node ⟨0, Nat.pos_of_ne_zero h⟩)
  output _ := .node (1 : Fin 2)

example : safeQuotient.wireCount = 5 := by decide

/-- At zero the fallback makes division legal, while a nonzero input is divided by itself. -/
example : safeQuotient.evaluateOutput selectRat id (fun _ => 0) () = some 0 ∧
    safeQuotient.evaluateOutput selectRat id (fun _ => 7) () = some 1 := by
  decide +kernel

/-- The direct reciprocal has a pole at zero, though the symbolic divisor is not zero. -/
private def reciprocal : UnboundedArithmeticCircuit ℚ Unit Unit where
  gateCount := 1
  gate _ := .div (.constant 1) (.input ())
  output _ := .node (0 : Fin 1)

private noncomputable def x : ArithmeticRationalFunction ℚ Unit :=
  algebraMap (MvPolynomial Unit ℚ) _ (MvPolynomial.X ())

example : reciprocal.ComputesRational (fun _ => x⁻¹) := by
  classical
  have hx : x ≠ 0 := by
    intro h
    apply MvPolynomial.X_ne_zero (R := ℚ) ()
    apply IsFractionRing.injective (MvPolynomial Unit ℚ) (ArithmeticRationalFunction ℚ Unit)
    simpa only [x, map_zero] using h
  unfold UnboundedArithmeticCircuit.ComputesRational
  have hvar : algebraMap (MvPolynomial Unit ℚ) (ArithmeticRationalFunction ℚ Unit)
      (MvPolynomial.X ()) = x := rfl
  constructor
  · intro i
    change Fin 1 at i
    have h : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.isLt)
    subst i
    simp [reciprocal, UnboundedArithmeticCircuit.evaluateGate,
      UnboundedArithmeticCircuit.prefixValues, Fin.snoc, UnboundedArithmeticGate.evaluate,
      UnboundedArithmeticGate.operandValue, Option.bind, hvar, hx]
  · intro b
    simp [reciprocal, UnboundedArithmeticCircuit.evaluateOutput,
      UnboundedArithmeticCircuit.evaluateGate, UnboundedArithmeticCircuit.prefixValues, Fin.snoc,
      UnboundedArithmeticGate.evaluate, UnboundedArithmeticGate.operandValue, Option.bind,
      hvar, hx]

example : ¬ reciprocal.ComputesPiecewise (fun input _ => (input ())⁻¹) := by
  intro h
  have h0 := (h (fun _ => 0)).1 (0 : Fin 1)
  simp [reciprocal, UnboundedArithmeticCircuit.evaluateGate,
    UnboundedArithmeticCircuit.prefixValues, Fin.snoc,
    UnboundedArithmeticGate.evaluate, UnboundedArithmeticGate.operandValue, Option.bind] at h0

/-- The presence of an undefined internal gate is detected even if its value is not observed. -/
private def unusedInvalid : UnboundedArithmeticCircuit ℚ Unit Unit where
  gateCount := 1
  gate _ := .div (.constant 1) (.constant 0)
  output _ := .input ()

example : ¬ unusedInvalid.ComputesPiecewise (fun input _ => input ()) := by
  intro h
  have h0 := (h (fun _ => 0)).1 (0 : Fin 1)
  simp [unusedInvalid, UnboundedArithmeticCircuit.evaluateGate,
    UnboundedArithmeticCircuit.prefixValues, Fin.snoc,
    UnboundedArithmeticGate.evaluate, UnboundedArithmeticGate.operandValue, Option.bind] at h0

/-- Two wires in sequence give depth two, not one. -/
example : safeQuotient.HasDepthAtMost 2 ∧ ¬ safeQuotient.HasDepthAtMost 1 := by
  constructor
  · intro i
    change Fin 2 at i
    fin_cases i <;> decide
  · intro h
    exact (by decide : ¬ safeQuotient.gateDepth (1 : Fin 2) ≤ 1) (h (1 : Fin 2))

/-- Repeated operand positions are separate wires, and both operations use every operand. -/
private def arithmetic : UnboundedArithmeticCircuit ℚ Unit Unit where
  gateCount := 2
  gate i := if h : i.val = 0 then
    .add (.input ()) [.input (), .constant 1]
  else
    let prev : ArithmeticOperand ℚ Unit i.val := .node ⟨0, Nat.pos_of_ne_zero h⟩
    .mul prev [prev, .constant 2]
  output _ := .node (1 : Fin 2)

example : arithmetic.wireCount = 6 ∧
    arithmetic.evaluateOutput selectRat id (fun _ => 2) () = some 50 := by
  decide +kernel

/-- Selecting a nonzero first value does not make an undefined operand legal. -/
example : (UnboundedArithmeticGate.select (.constant 1) [.node (0 : Fin 1)]).evaluate
    selectRat id (fun (_ : Unit) => 0) (fun _ => none) = none := by decide +kernel

/-- A one-output projection needs neither gates nor wires at any input arity. -/
example : IsPiecewiseArithmeticAC0 (inputs := Nat.succ) (outputs := fun _ => 1)
    (fun _ (input : Fin _ → ℚ) _ => input 0) := by
  refine ⟨0, 0, 0, fun n => ⟨⟨0, fun i => i.elim0, fun _ => .input (0 : Fin (n + 1))⟩, ?_⟩⟩
  exact ⟨Nat.zero_le _, (fun i => i.elim0), fun input => ⟨(fun i => i.elim0), fun _ => rfl⟩⟩

end CSLibExtTest.Complexity.Algebraic
