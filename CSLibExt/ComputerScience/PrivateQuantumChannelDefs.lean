/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Order
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Probability.ProbabilityMassFunction.Basic

/-!
# Private quantum channels: definitions

The definitions that the statements of
`WantedExt.ComputerScience.PrivateQuantumChannelWanted` use.

Alice sends an `n`-qubit pure state to Bob over a channel that an eavesdropper can monitor. She
and Bob share a random key `i`, drawn with probability `p i`. Alice appends an ancilla in a fixed
state `ρa`, applies the unitary `U i` and sends the result; Bob knows `i` and undoes it. The
eavesdropper, who does not know `i`, receives the mixture `∑ i, p i • U i (|φ⟩⟨φ| ⊗ ρa) (U i)†`;
the channel is **private** for a set `S` of pure states when this mixture is the same matrix `ρ0`
for every state `|φ⟩` in `S`, so it carries no information about which state was sent.

`n`-qubit pure states are unit vectors indexed by the computational basis `Fin n → ZMod 2`, as in
`Cslib.Crypto.QuantumOneTimePad`; `a` ancilla qubits make the total system `n + a` qubits, with
basis `(Fin n → ZMod 2) × (Fin a → ZMod 2)`. The key is drawn from a probability mass function `p`
and the key entropy is `InformationTheory.shannonEntropy p`, in bits.

## Main definitions

* `Cslib.Crypto.PrivateQuantumChannel.IsPureState`, `pureDensity`, `basisState`: pure states.
* `Cslib.Crypto.PrivateQuantumChannel.IsDensityMatrix`: ancilla states.
* `Cslib.Crypto.PrivateQuantumChannel.IsPrivateQuantumChannel`: the channel of Definition 3.1.

## References

* [M. Mosca, A. Tapp and R. de Wolf, *Private Quantum Channels and the Cost of Randomizing Quantum
  Information* (Definition 3.1)][mosca2000private]
-/

@[expose] public section

namespace Cslib.Crypto.PrivateQuantumChannel

open scoped Matrix ComplexOrder

/-- The computational basis of `n` qubits, the bit strings of length `n`. -/
abbrev Qubits (n : ℕ) : Type := Fin n → ZMod 2

/-- A pure `n`-qubit state: a unit vector of `ℂ^(2^n)`, indexed by the computational basis.

Source: [M. Mosca, A. Tapp and R. de Wolf, *Private Quantum Channels and the Cost of Randomizing
Quantum Information* (Definition 3.1, a set of pure n-qubit states)][mosca2000private]. -/
def IsPureState {n : ℕ} (φ : Qubits n → ℂ) : Prop :=
  star φ ⬝ᵥ φ = 1

/-- The density matrix `|φ⟩⟨φ|` of the vector `φ`: the entry at `(x, y)` is `φ x * conj (φ y)`.

Source: [M. Mosca, A. Tapp and R. de Wolf, *Private Quantum Channels and the Cost of Randomizing
Quantum Information* (Definition 3.1, the matrix |φ⟩⟨φ|)][mosca2000private]. -/
def pureDensity {n : ℕ} (φ : Qubits n → ℂ) : Matrix (Qubits n) (Qubits n) ℂ :=
  Matrix.vecMulVec φ (star φ)

/-- The classical basis state `|x⟩` of `n` qubits: the vector that is `1` at `x` and `0` elsewhere.

Source: [M. Mosca, A. Tapp and R. de Wolf, *Private Quantum Channels and the Cost of Randomizing
Quantum Information* (§5, the classical states C_k)][mosca2000private]. -/
def basisState {n : ℕ} (x : Qubits n) : Qubits n → ℂ :=
  Pi.single x 1

/-- A density matrix on the basis `X`: a positive semidefinite matrix of trace `1`.

Source: [M. Mosca, A. Tapp and R. de Wolf, *Private Quantum Channels and the Cost of Randomizing
Quantum Information* (Definition 3.1, the ancilla density matrix ρa)][mosca2000private]. -/
def IsDensityMatrix {X : Type*} [Fintype X] (ρ : Matrix X X ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- The key `i`, drawn with probability `p i`, selects the unitary `U i` on the message and `a`
ancilla qubits. The channel `[S, {√(p i) U i}, ρa, ρ0]` is **private** for the set `S` of pure
`n`-qubit states when the ancilla `ρa` is a density matrix and, for every `φ ∈ S`, the mixture
`∑ i, p i • U i (|φ⟩⟨φ| ⊗ ρa) (U i)†` is the same matrix `ρ0`. The matrix `|φ⟩⟨φ| ⊗ ρa` is the
Kronecker product, with the message first and the ancilla second. The definition does not require
`ρ0` to be a density matrix; when `S` is nonempty the equation makes it one.

Source: [M. Mosca, A. Tapp and R. de Wolf, *Private Quantum Channels and the Cost of Randomizing
Quantum Information* (Definition 3.1)][mosca2000private]. -/
def IsPrivateQuantumChannel {n a N : ℕ} (S : Set (Qubits n → ℂ))
    (U : Fin N → Matrix.unitaryGroup (Qubits n × Qubits a) ℂ) (p : PMF (Fin N))
    (ρa : Matrix (Qubits a) (Qubits a) ℂ)
    (ρ0 : Matrix (Qubits n × Qubits a) (Qubits n × Qubits a) ℂ) : Prop :=
  IsDensityMatrix ρa ∧
    ∀ φ ∈ S, ∑ i, ((p i).toReal : ℂ) • ((U i).1 * Matrix.kroneckerMap (· * ·) (pureDensity φ) ρa *
      ((U i).1)ᴴ) = ρ0

end Cslib.Crypto.PrivateQuantumChannel
