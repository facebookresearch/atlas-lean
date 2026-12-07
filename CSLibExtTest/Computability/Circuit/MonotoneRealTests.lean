/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Circuit.MonotoneReal
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

namespace Cslib.Circuits

private def minGate : ℝ × ℝ →o ℝ :=
  ⟨fun p => min p.1 p.2, fun _ _ h => min_le_min h.1 h.2⟩

private def maxGate : ℝ × ℝ →o ℝ :=
  ⟨fun p => max p.1 p.2, fun _ _ h => max_le_max h.1 h.2⟩

private def oneGate (f : ℝ × ℝ →o ℝ) (threshold : ℝ) : MonotoneRealCircuit 2 :=
  ⟨⟨.gate .empty (Line.monotoneReal f (.input 0) (.input 1)), fun _ => .gate (Fin.last 0)⟩,
    threshold⟩

private theorem oneGate_true (f : ℝ × ℝ →o ℝ) (t : ℝ) (a b : Bool) :
    oneGate f t ![a, b] = true ↔ t ≤ f (if a then 1 else 0, if b then 1 else 0) := by
  rw [MonotoneRealCircuit.apply_eq_true_iff]
  simp only [oneGate, Circuit.eval, Function.comp_apply, Program.trace_gateWire,
    Program.gateFunction_apply, Program.eval_gate_last, Line.eval_monotoneReal, Wire.elim_input,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rfl

-- The four truth table rows for min, including the 1 = threshold case.
example (a b : Bool) : oneGate minGate 1 ![a, b] = (a && b) := by
  apply Bool.eq_iff_iff.mpr
  rw [oneGate_true]
  cases a <;> cases b <;> norm_num [minGate, min_def]

-- The four truth table rows for max, with both input orders checked.
example (a b : Bool) : oneGate maxGate 1 ![a, b] = (a || b) := by
  apply Bool.eq_iff_iff.mpr
  rw [oneGate_true]
  cases a <;> cases b <;> norm_num [maxGate, max_def]

private def weighted : ℝ × ℝ →o ℝ :=
  ⟨fun p => 2 * p.1 + p.2, fun _ _ h =>
    add_le_add (mul_le_mul_of_nonneg_left h.1 (by norm_num)) h.2⟩

private def twiceMinusOne : ℝ × ℝ →o ℝ :=
  ⟨fun p => p.1 + p.2 - 1, fun _ _ h => sub_le_sub_right (add_le_add h.1 h.2) 1⟩

private def repeated (t : ℝ) : MonotoneRealCircuit 2 :=
  let p : Program monotoneRealSignature 2 1 :=
    .gate .empty (Line.monotoneReal weighted (.input 0) (.input 1))
  ⟨⟨p.gate (Line.monotoneReal twiceMinusOne (.gate (Fin.last 0)) (.gate (Fin.last 0))),
    fun _ => .gate (Fin.last 1)⟩, t⟩

private theorem repeated_true (t : ℝ) (a b : Bool) :
    repeated t ![a, b] = true ↔
      t ≤ (2 * (if a then 1 else 0) + (if b then 1 else 0)) * 2 - 1 := by
  rw [MonotoneRealCircuit.apply_eq_true_iff]
  simp only [repeated, Circuit.eval, Function.comp_apply, Program.trace_gateWire,
    Program.gateFunction_apply, Program.eval_gate_last, Line.eval_monotoneReal, Wire.elim_gate,
    Wire.elim_input, Matrix.cons_val_zero, Matrix.cons_val_one, weighted, twiceMinusOne, mul_two]
  rfl

-- Weighted inputs give first-wire output 2 and final output 2 + 2 - 1 = 3.
example : repeated 3 ![true, false] = true := by
  rw [repeated_true]
  norm_num

-- Reversing those inputs gives first-wire output 1 and final output 1 + 1 - 1 = 1.
example : repeated 3 ![false, true] = false := by
  rw [← Bool.not_eq_true, repeated_true]
  norm_num

-- Output 3 is rejected when the threshold is only slightly higher.
example : repeated (3 + 1 / 100) ![true, false] = false := by
  rw [← Bool.not_eq_true, repeated_true]
  norm_num

-- The designated wire may be an input, even with no gates at all.
private def projection : MonotoneRealCircuit 2 :=
  ⟨Circuit.wiring monotoneRealSignature (fun _ => 1), 1⟩

example : projection ![false, true] = true := by
  rw [MonotoneRealCircuit.apply_eq_true_iff]
  norm_num [projection]

example : projection ![true, false] = false := by
  rw [← Bool.not_eq_true, MonotoneRealCircuit.apply_eq_true_iff]
  norm_num [projection]

-- With no input wires, even the first gate is impossible.
private theorem zero_size_of_no_inputs {k : ℕ} (p : Program monotoneRealSignature 0 k) : k = 0 := by
  induction p with
  | empty => rfl
  | @gate k _ line ih =>
    subst k
    obtain ⟨_, a, _, _⟩ := line.exists_monotoneReal
    cases a with
    | input i | gate i => exact i.elim0

-- A zero-input program has no gates and hence cannot designate an output wire either.
example : IsEmpty (MonotoneRealCircuit 0) := by
  refine ⟨fun c => ?_⟩
  have hsize := zero_size_of_no_inputs c.circuit.program
  cases c.circuit.outputs 0 with
  | input i => exact i.elim0
  | gate i => exact (Fin.cast hsize i).elim0

-- Independent monotonicity check on a four-row real-gate circuit and a public API client.
example (a : Bool) : repeated 3 ![a, false] ≤ repeated 3 ![a, true] := by
  cases a with
  | false =>
    have h : repeated 3 ![false, false] = false := by
      rw [← Bool.not_eq_true, repeated_true]
      norm_num
    simp [h]
  | true =>
    have h : repeated 3 ![true, true] = true := by
      rw [repeated_true]
      norm_num
    simp [h]

example {x y : Fin 2 → Bool} (h : x ≤ y) : repeated 3 x ≤ repeated 3 y :=
  (repeated 3).monotone h

end Cslib.Circuits
