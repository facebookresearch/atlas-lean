/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`lean/ComparatorChallenges/QACParity.lean`, lines 19–59 (`openai/math` at
`3344da59991ed94f9ba711217b29c1d760badfa6`).
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: OpenAI (project attribution in `lean/formalization.yaml`).
Adapted portions: the gate type and its support, the disjoint-support layer, the layer and
circuit products, and the parity success probability. This version indexes basis states by
`Fin (2 ^ N)` and reads qubits with `qBit`, takes a controlled NOT as the permutation matrix
of `mcnotIndex`, and places the input on the qubits of an embedding.
-/

module

public import CSLibExt.Computability.Complexity.QuantumGates.MultiControlledNot
public import CSLibExt.Computability.Complexity.QuantumGates.QFTCircuit
public import Mathlib.LinearAlgebra.Matrix.Permutation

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

/-- The multiply controlled NOT basis map `mcnotIndex`, bundled as a permutation of basis
indices for a target outside the controls. With no controls it is an unconditional NOT. -/
def controlledNotEquiv {N : ℕ} (controls : Finset (Fin N)) (target : Fin N)
    (h : target ∉ controls) : Equiv.Perm (Fin (2 ^ N)) :=
  Function.Involutive.toPerm
    (mcnotIndex N (((List.finRange N).filter fun q => decide (q ∈ controls)).map Fin.val)
      target.val)
    (mcnotIndex_mcnotIndex fun hm => by
      obtain ⟨q, hq, heq⟩ := List.mem_map.mp hm
      exact h (Fin.ext heq ▸ of_decide_eq_true (List.mem_filter.mp hq).2))

@[simp]
theorem controlledNotEquiv_apply {N : ℕ} (controls : Finset (Fin N)) (target : Fin N)
    (h : target ∉ controls) (s : Fin (2 ^ N)) :
    controlledNotEquiv controls target h s =
      mcnotIndex N (((List.finRange N).filter fun q => decide (q ∈ controls)).map Fin.val)
        target.val s :=
  rfl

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
  | .localGate q U => ⟨singleQubitGate N q U, singleQubitGate_mem_unitaryGroup q.isLt U.2⟩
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
