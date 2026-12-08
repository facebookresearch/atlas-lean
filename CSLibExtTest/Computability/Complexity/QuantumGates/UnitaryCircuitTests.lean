/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.QuantumGates.UnitaryCircuit
import CSLibExt.Computability.Complexity.QuantumGates.UnitaryCircuitClients

/-! # Exact convention tests for finite unitary circuits -/

namespace CSLibExtTest.Computability.Complexity.QuantumGates.UnitaryCircuitTests

set_option autoImplicit false

open Cslib.Complexity.Classes Cslib.Complexity.Classes.QuantumGates
open Cslib.Complexity.Classes.UnitaryCircuit
open scoped Matrix

#print axioms matrix_andThen
#print axioms matrix_adjoint
#print axioms matrix_parallel_mulVec_tensorProd
#print axioms matrix_rename_conj
#print axioms rename_place
#print axioms matrix_ofLegacy
#print axioms matrix_swap_eq_permute
#print axioms bell_zero
#print axioms matrix_ofQFT
#print axioms matrix_ofQFT_qftGates

-- Zero-wire identity.
example : (skip 0).matrix *ᵥ Pi.single 0 1 = Pi.single 0 1 := by
  rw [matrix_skip, Matrix.one_mulVec]

-- Genuine one-wire gates without a dummy wire.
example : (hadamardOn (n := 1) 0).matrix *ᵥ Pi.single 0 1 =
    (Real.sqrt 2 : ℂ)⁻¹ • (Pi.single 0 1 + Pi.single 1 1) :=
  hadamardOn_basis_zero 0 (by decide) 0 (by decide)

example : (x (n := 1) 0).matrix *ᵥ Pi.single 0 1 = Pi.single 1 1 :=
  x_basis 0 (by decide) 0

-- Checked wire-list parsing rejects repeated and out-of-range wires.
example : (ofList? 3 [2, 0]).isSome := by decide
example : ofList? 3 [2, 2] = none := by decide
example : ofList? 3 [3, 0] = none := by decide
example : ofList? 2 [0, 0] = none := by decide

-- Nonadjacent CNOT with wire 0 least significant: |100⟩ = index 4, |101⟩ = index 5.
example : (cnot (n := 3) 2 0).matrix *ᵥ Pi.single 4 1 = Pi.single 5 1 :=
  cnot_basis 2 0 (by decide) (by decide) (by decide) 4

example : (cnot (n := 3) 0 2).matrix *ᵥ Pi.single 4 1 = Pi.single 4 1 :=
  cnot_basis 0 2 (by decide) (by decide) (by decide) 4

-- Nonadjacent SWAP on wires 2 and 0 sends |100⟩ (index 4) to |001⟩ (index 1).
example : (swap (n := 3) 2 0).matrix *ᵥ Pi.single 4 1 = Pi.single 1 1 := by
  rw [matrix_swap_eq_permute, permute_basis]
  rfl

-- Reversed execution order: two noncommuting CNOTs give distinct outputs on |01⟩ (index 1).
example : ((cnot (n := 2) 0 1).andThen (cnot 1 0)).matrix *ᵥ Pi.single 1 1 = Pi.single 2 1 := by
  rw [matrix_andThen, ← Matrix.mulVec_mulVec, cnot_basis, cnot_basis]
  rfl

example : ((cnot (n := 2) 1 0).andThen (cnot 0 1)).matrix *ᵥ Pi.single 1 1 = Pi.single 3 1 := by
  rw [matrix_andThen, ← Matrix.mulVec_mulVec, cnot_basis, cnot_basis]
  rfl

-- A diagonal non-real gate distinguishes adjoint from transpose (missing complex conjugation).
private noncomputable def phaseGate : UnitaryCircuit 1 :=
  ofGate ⟨complexOfGRatMatrix sGate, Matrix.mem_unitaryGroup_iff'.mpr sGate_unitary⟩

example : phaseGate.adjoint.matrix 1 1 = -Complex.I := by
  simp [phaseGate, Matrix.conjTranspose_apply, complexOfGRatMatrix_sGate]

example : phaseGate.adjoint.matrix 1 1 ≠ phaseGate.matrix.transpose 1 1 := by
  simp only [matrix_adjoint, Matrix.conjTranspose_apply, Matrix.transpose_apply,
    phaseGate, matrix_ofGate]
  rw [complexOfGRatMatrix_sGate]
  intro h
  have him := congrArg Complex.im h
  norm_num at him

-- Ordered placement on nonadjacent wires preserves wire order and spectators set to 1.
private def outerWires : Fin 2 ↪ Fin 3 :=
  ⟨![2, 0], by decide⟩

example : (place outerWires (cnot (n := 2) 0 1).eval).matrix 7 6 = 1 := by
  rw [matrix_place_apply, ite_eq_left (by decide)]
  change (cnot (n := 2) 0 1).matrix 3 1 = 1
  have h := congrFun (cnot_basis 0 1 (by decide) (by decide) (by decide : 1 < 2) 1) 3
  simpa only [Matrix.mulVec_single_one, Matrix.col_apply, show cnotIndex 2 0 1 1 = 3 by decide,
    Pi.single_eq_same] using h

example : (place outerWires (cnot (n := 2) 0 1).eval).matrix 5 6 = 0 := by
  rw [matrix_place_apply, ite_eq_right (by decide)]

-- A non-involutive wire permutation distinguishes the forward basis action from its inverse.
example : (permute (finRotate 3)).matrix 2 1 = 1 := by
  rw [permute, matrix_ofGate]
  change ((basisPerm (finRotate 3))⁻¹).toPEquiv.toMatrix 2 1 = (1 : ℂ)
  rw [PEquiv.toMatrix_toPEquiv_apply, Pi.single_apply, ite_eq_left (by decide)]

-- Literal indices 2 and 3 have their high control bit set.
example : (x (n := 1) 0).controlled.matrix 3 2 = 1 := by
  change (x (n := 1) 0).controlled.matrix (qubitSplit 1 1 (1, 1)) (qubitSplit 1 1 (0, 1)) = 1
  rw [matrix_controlled_apply]
  norm_num [x, singleQubitGate, complexOfGRatMatrix_xGate, qBit, Fin.forall_fin_one]

-- Parallel composition: X on the low tensor factor preserves the high spectator bit.
example : ((x (n := 1) 0).parallel (skip 1)).matrix 3 2 = 1 := by
  change ((x (n := 1) 0).parallel (skip 1)).matrix (qubitSplit 1 1 (1, 1))
    (qubitSplit 1 1 (0, 1)) = 1
  rw [matrix_parallel_apply, x, matrix_ofGate, matrix_skip]
  norm_num [singleQubitGate, complexOfGRatMatrix_xGate, qBit, Fin.forall_fin_one]

end CSLibExtTest.Computability.Complexity.QuantumGates.UnitaryCircuitTests
