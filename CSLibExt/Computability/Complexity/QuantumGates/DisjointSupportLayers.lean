/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.QuantumGates.MultiControlledNot
public import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Disjoint-support quantum layers

A physical layer applies single-qubit complex unitaries and multiply controlled NOT gates on
pairwise disjoint sets of qubits. A controlled NOT is primitive here, not its implementation
as a list of two-qubit gates. The number of controls is bounded only by the register width.
A circuit's depth counts its listed layers; the first listed layer acts first.

An embedding designates which qubits hold the input. All other qubits begin at zero. The
parity success probability sums Born mass over all output strings with the correct value at
the designated qubit, with no restriction on the other bits.

Model reference: the definitions in
[QACParity.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/QACParity.lean#L10-L59).
No circuit lower bound is asserted here.
-/

@[expose] public section

namespace Cslib.Complexity.Classes.QuantumGates

open scoped Kronecker Matrix

/-- Applying a single-qubit unitary at one position, with identity on the other positions. -/
noncomputable def singleQubitUnitary {N : ℕ} (q : Fin N)
    (U : Matrix.unitaryGroup (Fin 2) ℂ) : Matrix.unitaryGroup (Fin (2 ^ N)) ℂ :=
  match N with
  | 0 => q.elim0
  | n + 1 =>
    let e : Fin (2 ^ (n + 1)) ≃ Fin 2 × (Fin n → Fin 2) :=
      finFunctionFinEquiv.symm.trans (Fin.insertNthEquiv (fun _ => Fin 2) q).symm
    let I : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ := 1
    ⟨((U : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ I).submatrix e e,
      Matrix.submatrix_equiv_mem_unitary.mpr (Matrix.kronecker_mem_unitary U.property (one_mem _))⟩

/-- The existing multiply controlled NOT action, bundled as a basis permutation for distinct
control and target positions. In particular, zero controls give an unconditional NOT. -/
def controlledNotEquiv {N : ℕ} (controls : Finset (Fin N)) (target : Fin N)
    (h : target ∉ controls) : Equiv.Perm (Fin (2 ^ N)) := by
  let cs := ((List.finRange N).filter fun q => decide (q ∈ controls)).map Fin.val
  have ht : target.val ∉ cs := by
    intro hm
    obtain ⟨q, hq, heq⟩ := List.mem_map.mp hm
    exact h (Fin.ext heq ▸ of_decide_eq_true (List.mem_filter.mp hq).2)
  refine ⟨mcnotIndex N cs target.val, mcnotIndex N cs target.val, ?_, ?_⟩ <;>
    exact mcnotIndex_mcnotIndex ht

/-- The unitary operator of the basis permutation induced by a multiply controlled NOT. -/
noncomputable def controlledNotUnitary {N : ℕ} (controls : Finset (Fin N)) (target : Fin N)
    (h : target ∉ controls) : Matrix.unitaryGroup (Fin (2 ^ N)) ℂ := by
  let p := controlledNotEquiv controls target h
  refine ⟨(p⁻¹).permMatrix ℂ, Matrix.mem_unitaryGroup_iff.mpr ?_⟩
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul,
    inv_mul_cancel, Matrix.permMatrix_one]

/-- The controlled NOT moves a column's basis state according to its basis permutation. -/
theorem controlledNotUnitary_mulVec {N : ℕ} (c : Finset (Fin N)) (q : Fin N)
    (h : q ∉ c) (v : Fin (2 ^ N) → ℂ) :
    ((controlledNotUnitary c q h : Matrix.unitaryGroup _ ℂ) : Matrix _ _ ℂ) *ᵥ v =
      v ∘ (controlledNotEquiv c q h).symm :=
  Matrix.permMatrix_mulVec _

/-- An arbitrary one-qubit unitary, or a NOT conditional on any finite set of other qubits. -/
inductive PhysicalQuantumGate (N : ℕ) where
  | localGate (qubit : Fin N) (U : Matrix.unitaryGroup (Fin 2) ℂ)
  | controlledNot (controls : Finset (Fin N)) (target : Fin N) (hne : target ∉ controls)

/-- A gate uses its target and every one of its control qubits. -/
def PhysicalQuantumGate.support {N : ℕ} : PhysicalQuantumGate N → Finset (Fin N)
  | .localGate q _ => {q}
  | .controlledNot c q _ => insert q c

/-- The unitary semantics of a physical gate. -/
noncomputable def PhysicalQuantumGate.unitary {N : ℕ} :
    PhysicalQuantumGate N → Matrix.unitaryGroup (Fin (2 ^ N)) ℂ
  | .localGate q U => singleQubitUnitary q U
  | .controlledNot c q h => controlledNotUnitary c q h

/-- A simultaneous layer, represented by a list whose gates have pairwise disjoint supports. -/
structure DisjointSupportLayer (N : ℕ) where
  /-- Gates in the layer, with the list providing the order of multiplication. -/
  gates : List (PhysicalQuantumGate N)
  /-- No qubit occurs in two different gates of the layer. -/
  disjoint : gates.Pairwise fun g g' => Disjoint g.support g'.support

/-- Product of the gate operators in the layer. An empty layer is the identity. -/
noncomputable def DisjointSupportLayer.unitary {N : ℕ} (L : DisjointSupportLayer N) :
    Matrix.unitaryGroup (Fin (2 ^ N)) ℂ :=
  (L.gates.map PhysicalQuantumGate.unitary).prod

/-- A physical circuit on a fixed register, in chronological order of its layers. -/
abbrev DisjointSupportCircuit (N : ℕ) := List (DisjointSupportLayer N)

/-- The depth counts layers, including any explicitly listed empty layer. -/
def DisjointSupportCircuit.depth {N : ℕ} (C : DisjointSupportCircuit N) : ℕ := C.length

/-- Compose the layers with the earliest one acting first on a column state. -/
noncomputable def DisjointSupportCircuit.unitary {N : ℕ} (C : DisjointSupportCircuit N) :
    Matrix.unitaryGroup (Fin (2 ^ N)) ℂ :=
  ((C.map DisjointSupportLayer.unitary).reverse).prod

/-- Appending a later circuit multiplies its operator on the left. -/
theorem DisjointSupportCircuit.unitary_append {N : ℕ} (C D : DisjointSupportCircuit N) :
    (C ++ D : DisjointSupportCircuit N).unitary = D.unitary * C.unitary := by
  simp [DisjointSupportCircuit.unitary, List.reverse_append, List.prod_append]

/-- Sum the Born probabilities of all final strings with correct parity on `out`.
The initial word extends the input from `place` by zero on all other qubits. -/
noncomputable def DisjointSupportCircuit.paritySuccess {n N : ℕ} (C : DisjointSupportCircuit N)
    (place : Fin n ↪ Fin N) (out : Fin N) (x : Fin n → Fin 2) : ℝ :=
  let U : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ := C.unitary
  ∑ y : Fin (2 ^ N), if qBit out.val y.val = ∑ i, x i then
    Complex.normSq (U y (finFunctionFinEquiv (Function.extend place x 0))) else 0

end Cslib.Complexity.Classes.QuantumGates
