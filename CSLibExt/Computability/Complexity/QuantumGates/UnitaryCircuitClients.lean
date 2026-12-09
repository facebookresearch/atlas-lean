/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.QuantumGates.UnitaryCircuit

/-!
# Two clients of finite unitary circuits

`bell` uses the public Hadamard and low-controlled NOT constructors. `ofQFT` translates a
well-formed `QFTGate` list gate by gate so that Atlas's existing `qftCircuitMatrix_qftGates`
theorem transfers directly to `UnitaryCircuit`.
-/

@[expose] public section

namespace Cslib.Complexity.Classes.UnitaryCircuit

set_option autoImplicit false

open QuantumGates
open scoped Matrix

/-- Two-qubit Bell-state preparation circuit: `H` on wire `0`, then `CNOT` with control `0` and
target `1`. -/
noncomputable def bell : UnitaryCircuit 2 := (hadamardOn 0).andThen (cnot 0 1)

/-- Acting on `|00⟩` (`Pi.single 0 1`), `bell` produces
`(Real.sqrt 2 : ℂ)⁻¹ • (|00⟩ + |11⟩)` (`Pi.single 0 1 + Pi.single 3 1`). -/
theorem bell_zero : bell.matrix *ᵥ Pi.single 0 1 =
    (Real.sqrt 2 : ℂ)⁻¹ • (Pi.single 0 1 + Pi.single 3 1) := by
  have hh := hadamardOn_basis_zero 0 (by decide : 0 < 2) 0 (by decide)
  have hc (j : Fin 4) := cnot_basis 0 1 (by decide) (by decide) (by decide : 1 < 2) j
  rw [bell, matrix_andThen, ← Matrix.mulVec_mulVec, hh, Matrix.mulVec_smul, Matrix.mulVec_add,
    show setQBit 2 0 1 0 = 1 by decide, hc, hc]
  rfl

/-- Translate a well-formed `QFTGate` list on `n` qubits gate by gate into `UnitaryCircuit n`. -/
noncomputable def ofQFT {n : ℕ} (gs : List QFTGate) (h : ∀ g ∈ gs, QFTGateWellFormed n g) :
    UnitaryCircuit n :=
  ofList gs (qftGateMatrix n) fun g hg => qftGateMatrix_mem_unitaryGroup (h g hg)

/-- Exact matrix agreement between `ofQFT` and Atlas's `qftCircuitMatrix` on every well-formed
`QFTGate` list. -/
theorem matrix_ofQFT {n : ℕ} (gs : List QFTGate) (h : ∀ g ∈ gs, QFTGateWellFormed n g) :
    (ofQFT gs h).matrix = qftCircuitMatrix n gs := matrix_ofList _ _ _

/-- The translated Atlas QFT circuit on `n` qubits denotes `qftMatrix (2 ^ n)`. -/
theorem matrix_ofQFT_qftGates (n : ℕ) :
    (ofQFT (qftGates n) (qftGates_wellFormed n)).matrix =
      MathlibExt.QuantumInformation.Finite.QuantumFourierTransform.qftMatrix (2 ^ n) :=
  (matrix_ofQFT _ _).trans (qftCircuitMatrix_qftGates n)

end Cslib.Complexity.Classes.UnitaryCircuit
