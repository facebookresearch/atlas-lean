/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.QuantumGates.QFTCircuit

/-!
# Tests: exact QFT circuit
-/

@[expose] public section

namespace Cslib.Complexity.Classes.Tests

set_option autoImplicit false

open Cslib.Complexity.Classes Cslib.Complexity.Classes.QuantumGates
open MathlibExt.QuantumInformation.Finite.QuantumFourierTransform
open MathlibExt.Quantum.UnitaryErrorBudget
open scoped Matrix

#print axioms hadamard_mem_unitaryGroup
#print axioms singleQubitGate_mem_unitaryGroup
#print axioms controlledPhase_mem_unitaryGroup
#print axioms qftGateMatrix_mem_unitaryGroup
#print axioms qftGates_wellFormed
#print axioms qftRotationGates_length
#print axioms qftSwapGates_length
#print axioms qftGates_length_le
#print axioms qftCircuitMatrix_append
#print axioms qftCircuitMatrix_eq_circuitProd
#print axioms qftCircuitMatrix_qftGates

private theorem q00 : qBit 0 0 = 0 := by decide
private theorem q01 : qBit 0 1 = 1 := by decide
private theorem q02 : qBit 0 2 = 0 := by decide
private theorem q03 : qBit 0 3 = 1 := by decide
private theorem q10 : qBit 1 0 = 0 := by decide
private theorem q11 : qBit 1 1 = 0 := by decide
private theorem q12 : qBit 1 2 = 1 := by decide
private theorem q13 : qBit 1 3 = 1 := by decide
private theorem phase_two : Complex.exp (2 * Real.pi * Complex.I / 2 ^ 2) = Complex.I := by
  have h : (2 * (Real.pi : ℂ) * Complex.I / 2 ^ 2) = Real.pi / 2 * Complex.I := by
    field_simp
  rw [h]
  exact Complex.exp_pi_div_two_mul_I
private theorem phase_one : Complex.exp (2 * Real.pi * Complex.I / 2 ^ 1) = -1 := by
  have h : (2 * (Real.pi : ℂ) * Complex.I / 2 ^ 1) = Real.pi * Complex.I := by
    field_simp
  rw [h]
  exact Complex.exp_pi_mul_I
private theorem phase_zero : Complex.exp (2 * Real.pi * Complex.I / 2 ^ (0:ℕ)) = 1 := by
  have h : (2 * (Real.pi : ℂ) * Complex.I / 2 ^ (0:ℕ)) = 2 * Real.pi * Complex.I := by
    simp
  rw [h]
  exact Complex.exp_two_pi_mul_I

/-- `qftStage 0` is `[QFTGate.hadamard 0]`. -/
theorem qftCircuit_stage_zero : qftStage 0 = [QFTGate.hadamard 0] := rfl
#print axioms qftCircuit_stage_zero

/-- At `n = 3`, `qftRotationGates 3` is the six-gate `n = 3` list. -/
theorem qftCircuit_rotation_three : qftRotationGates 3 =
    [QFTGate.hadamard 2, QFTGate.controlledR 1 2 2,
      QFTGate.controlledR 0 2 3, QFTGate.hadamard 1,
      QFTGate.controlledR 0 1 2, QFTGate.hadamard 0] := rfl
#print axioms qftCircuit_rotation_three

/-- `qftSwapGates 3` is `[QFTGate.swap 0 2]`. -/
theorem qftCircuit_swap_three : qftSwapGates 3 = [QFTGate.swap 0 2] := rfl
#print axioms qftCircuit_swap_three

/-- `qftSwapGates 4` is `[QFTGate.swap 0 3, QFTGate.swap 1 2]`. -/
theorem qftCircuit_swap_four :
    qftSwapGates 4 = [QFTGate.swap 0 3, QFTGate.swap 1 2] := rfl
#print axioms qftCircuit_swap_four

/-- `qftGates 1` is `[QFTGate.hadamard 0]`. -/
theorem qftCircuit_gates_one : qftGates 1 = [QFTGate.hadamard 0] := rfl
#print axioms qftCircuit_gates_one

/-- `qftGates 0` is `[]`. -/
theorem qftCircuit_gates_zero : qftGates 0 = [] := rfl
#print axioms qftCircuit_gates_zero

/-- Rotation lengths at `n = 0,1,2,3,4,5` are `0,1,3,6,10,15`. -/
theorem qftCircuit_rotation_lengths :
    (qftRotationGates 0).length = 0 ∧
    (qftRotationGates 1).length = 1 ∧
    (qftRotationGates 2).length = 3 ∧
    (qftRotationGates 3).length = 6 ∧
    (qftRotationGates 4).length = 10 ∧
    (qftRotationGates 5).length = 15 := by decide
#print axioms qftCircuit_rotation_lengths

/-- Swap lengths at `n = 0,1,2,3,4,5` are `0,0,1,1,2,2`. -/
theorem qftCircuit_swap_lengths :
    (qftSwapGates 0).length = 0 ∧
    (qftSwapGates 1).length = 0 ∧
    (qftSwapGates 2).length = 1 ∧
    (qftSwapGates 3).length = 1 ∧
    (qftSwapGates 4).length = 2 ∧
    (qftSwapGates 5).length = 2 := by decide
#print axioms qftCircuit_swap_lengths

/-- Total lengths at `n = 0,1,2,3,4,5` are `0,1,4,7,12,17`. -/
theorem qftCircuit_gates_lengths :
    (qftGates 0).length = 0 ∧
    (qftGates 1).length = 1 ∧
    (qftGates 2).length = 4 ∧
    (qftGates 3).length = 7 ∧
    (qftGates 4).length = 12 ∧
    (qftGates 5).length = 17 := by decide
#print axioms qftCircuit_gates_lengths

/-- At `n = 2`, `(qftGates 2).length = 2 ^ 2`; bound tight at `n = 2`. -/
theorem qftCircuit_gates_two_sq : (qftGates 2).length = 2 ^ 2 := by decide
#print axioms qftCircuit_gates_two_sq

/-- At `n = 5`, rotation length is `5 * (5 + 1) / 2`. -/
theorem qftCircuit_rotation_five :
    (qftRotationGates 5).length = 5 * (5 + 1) / 2 :=
  qftRotationGates_length 5
#print axioms qftCircuit_rotation_five

/-- `QFTGate.hadamard 2` is not well-formed at `n = 2`. -/
theorem qftCircuit_ill_hadamard :
    ¬ QFTGateWellFormed 2 (QFTGate.hadamard 2) := by
  simp only [QFTGateWellFormed]
  omega
#print axioms qftCircuit_ill_hadamard

/-- `controlledR 1 1 2` (control equals target) is ill-formed at `n = 3`. -/
theorem qftCircuit_ill_controlled :
    ¬ QFTGateWellFormed 3 (QFTGate.controlledR 1 1 2) := by
  simp only [QFTGateWellFormed]
  omega
#print axioms qftCircuit_ill_controlled

/-- `swap 2 1` (decreasing pair) is not well-formed at `n = 4`. -/
theorem qftCircuit_ill_swap :
    ¬ QFTGateWellFormed 4 (QFTGate.swap 2 1) := by
  simp only [QFTGateWellFormed]
  omega
#print axioms qftCircuit_ill_swap

/-- At `n = 1`, `singleQubitGate 1 0 hadamard = qftMatrix 2` with entries
`1/√2, 1/√2, 1/√2, -1/√2`. -/
theorem qftCircuit_single_one :
    singleQubitGate 1 0 hadamard = qftMatrix 2 := by
  ext s t
  fin_cases s <;> fin_cases t <;>
    simp [singleQubitGate, qftMatrix, hadamard, qBit]
  have h : (2 * (Real.pi : ℂ) * Complex.I / 2) = Real.pi * Complex.I := by
    field_simp
  rw [h, Complex.exp_pi_mul_I]
  ring
#print axioms qftCircuit_single_one

/-- At `n = 2`, the circuit matrix is `I ^ (j * k) / 2` on `Fin 4`. -/
theorem qftCircuit_two_entries : qftCircuitMatrix 2 (qftGates 2) =
    Matrix.of fun j k : Fin 4 => Complex.I ^ (j.val * k.val) / 2 := by
  rw [qftCircuitMatrix_qftGates]
  exact qftMatrix_four
#print axioms qftCircuit_two_entries

private theorem rot_two_entry :
    (qftCircuitMatrix 2 (qftRotationGates 2)) 1 1 = -1 / 2 := by
  have hrot : qftRotationGates 2 =
      [QFTGate.hadamard 1, QFTGate.controlledR 0 1 2,
        QFTGate.hadamard 0] := rfl
  rw [hrot]
  simp only [qftCircuitMatrix, List.foldl_cons, List.foldl_nil,
    qftGateMatrix, Matrix.mul_one, Matrix.mul_apply]
  show (∑ j : Fin 4, singleQubitGate 2 0 hadamard 1 j *
    ∑ j_1 : Fin 4, controlledR 2 0 1 2 j j_1 *
      singleQubitGate 2 1 hadamard j_1 1) = -1 / 2
  simp only [Fin.sum_univ_four]
  simp [controlledR, controlledPhase, singleQubitGate,
    Fin.forall_fin_two, q00, q01, q02, q03, q10, q11, q12, q13,
    hadamard, phase_two]
  have hsqrt : Real.sqrt 2 * Real.sqrt 2 = 2 :=
    Real.mul_self_sqrt (by norm_num)
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, hsqrt]
    norm_num
  rw [← mul_inv, h2]
  norm_num

private theorem qft_two_entry :
    (qftMatrix (2 ^ 2)) 1 1 = Complex.I / 2 := by
  show (qftMatrix 4) 1 1 = Complex.I / 2
  rw [qftMatrix_four]
  simp

/-- At `n = 2`, the rotation part alone misses `qftMatrix 4`: entry `(1,1)` is
`-1/2` versus `I/2`, so the reversal stage of `qftGates 2` cannot simply be dropped. -/
theorem qftCircuit_swaps_needed :
    qftCircuitMatrix 2 (qftRotationGates 2) ≠ qftMatrix (2 ^ 2) := by
  intro h
  have hcongr := congrArg (fun M => M (1 : Fin (2 ^ 2)) 1) h
  rw [rot_two_entry, qft_two_entry] at hcongr
  have him := congrArg Complex.im hcongr
  simp at him
#print axioms qftCircuit_swaps_needed

private theorem phase_one_div :
    Complex.exp (2 * Real.pi * Complex.I / 2) = -1 := by
  have h : (2 * (Real.pi : ℂ) * Complex.I / 2) = Real.pi * Complex.I := by
    field_simp
  rw [h]
  exact Complex.exp_pi_mul_I

/-- At `n = 2`, `controlledR 2 0 1 2` diagonal is `I` at `s = 3`, else `1`. -/
theorem qftCircuit_controlledR_two_diag (s : Fin (2 ^ 2)) :
    controlledR 2 0 1 2 s s = (if s.val = 3 then Complex.I else 1) := by
  fin_cases s <;> simp [controlledR, controlledPhase, q00, q01, q02, q03,
    q10, q11, q12, q13, phase_two]
#print axioms qftCircuit_controlledR_two_diag

/-- At `n = 2`, `controlledR 2 0 1 2` off-diagonal entries vanish. -/
theorem qftCircuit_controlledR_two_off (s t : Fin (2 ^ 2)) (h : s ≠ t) :
    controlledR 2 0 1 2 s t = 0 := by
  simp [controlledR, controlledPhase, h]
#print axioms qftCircuit_controlledR_two_off

/-- At `n = 2`, `controlledR 2 0 1 1` diagonal is `-1` at `s = 3`, else `1`. -/
theorem qftCircuit_controlledR_one_diag (s : Fin (2 ^ 2)) :
    controlledR 2 0 1 1 s s = (if s.val = 3 then -1 else 1) := by
  fin_cases s <;> simp [controlledR, controlledPhase, q00, q01, q02, q03,
    q10, q11, q12, q13, phase_one_div]
#print axioms qftCircuit_controlledR_one_diag

/-- At `n = 2`, `controlledR 2 0 1 1` off-diagonal entries vanish. -/
theorem qftCircuit_controlledR_one_off (s t : Fin (2 ^ 2)) (h : s ≠ t) :
    controlledR 2 0 1 1 s t = 0 := by
  simp [controlledR, controlledPhase, h]
#print axioms qftCircuit_controlledR_one_off

/-- For any `n c t`, `controlledR n c t 0 = 1` (phase `1`). -/
theorem qftCircuit_controlledR_zero (n c t : ℕ) :
    controlledR n c t 0 = 1 := by
  simp only [controlledR]
  rw [phase_zero]
  simp [controlledPhase]
#print axioms qftCircuit_controlledR_zero

/-- For any `n c t z`, `controlledPhase n c t z` is symmetric in `c t`. -/
theorem qftCircuit_controlledPhase_symm (n c t : ℕ) (z : ℂ) :
    controlledPhase n c t z = controlledPhase n t c z := by
  simp [controlledPhase, And.comm]
#print axioms qftCircuit_controlledPhase_symm

/-- `Complex.exp (2 * π * I / 2 ^ 1) = -1`. -/
theorem qftCircuit_phase_one :
    Complex.exp (2 * Real.pi * Complex.I / 2 ^ 1) = -1 :=
  phase_one
#print axioms qftCircuit_phase_one

/-- `Complex.exp (2 * π * I / 2 ^ 2) = Complex.I`. -/
theorem qftCircuit_phase_two :
    Complex.exp (2 * Real.pi * Complex.I / 2 ^ 2) = Complex.I :=
  phase_two
#print axioms qftCircuit_phase_two

/-- At `n = 1, p = 1`, `singleQubitGate 1 1 hadamard = hadamard 0 0 • 1`. -/
theorem qftCircuit_single_out_of_range :
    singleQubitGate 1 1 hadamard = hadamard 0 0 • 1 := by
  ext s t
  fin_cases s <;> fin_cases t <;>
    simp [singleQubitGate, q00, q01, q10, q11, hadamard]
#print axioms qftCircuit_single_out_of_range

/-- `hadamard 0 0 = ((1 / Real.sqrt 2 : ℝ) : ℂ)`. -/
theorem qftCircuit_hadamard_entry :
    hadamard 0 0 = ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
  simp [hadamard]
#print axioms qftCircuit_hadamard_entry

/-- At `n = 3`, the whole circuit matrix is unitary. -/
theorem qftCircuit_unitary_three :
    qftCircuitMatrix 3 (qftGates 3) ∈
      Matrix.unitaryGroup (Fin (2 ^ 3)) ℂ := by
  rw [qftCircuitMatrix_qftGates]
  exact qftMatrix_mem_unitaryGroup _
#print axioms qftCircuit_unitary_three

/-- At `n = 3`, each gate matrix is unitary (error-budget hypothesis). -/
theorem qftCircuit_error_budget_three (i : Fin (qftGates 3).length) :
    qftGateMatrix 3 (qftGates 3)[i] ∈
      Matrix.unitaryGroup (Fin (2 ^ 3)) ℂ := by
  apply qftGateMatrix_mem_unitaryGroup
  apply qftGates_wellFormed
  exact List.getElem_mem i.isLt
#print axioms qftCircuit_error_budget_three

/-- At `n = 2`, circuit splits into swaps times rotations. -/
theorem qftCircuit_compose_two : qftCircuitMatrix 2 (qftGates 2) =
    qftCircuitMatrix 2 (qftSwapGates 2) *
      qftCircuitMatrix 2 (qftRotationGates 2) := by
  have h : qftGates 2 = qftRotationGates 2 ++ qftSwapGates 2 := rfl
  rw [h, qftCircuitMatrix_append]
#print axioms qftCircuit_compose_two

end Cslib.Complexity.Classes.Tests
