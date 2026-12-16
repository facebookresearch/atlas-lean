/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.ComputerScience.PrivateQuantumChannelDefs
public import MathlibExt.InformationTheory.FiniteEntropy

/-!
# Private quantum channels need `2n` bits of key

A private quantum channel that hides every `n`-qubit pure state uses key entropy at least `2n`
bits, with or without ancilla qubits, and so at least `2 ^ (2 * n)` keys; the quantum one-time pad
(`Cslib.Crypto.QuantumOneTimePad`) attains `2n` bits. A channel that only hides the classical
basis states of `n` qubits needs key entropy at least `n` bits.

## References

* [M. Mosca, A. Tapp and R. de Wolf, *Private Quantum Channels and the Cost of Randomizing Quantum
  Information* (Theorem 5.3 and Corollary 5.4)][mosca2000private]
-/

@[expose] public section

namespace Cslib.Crypto.PrivateQuantumChannel

/-- **Private quantum channels need `2n` bits of key.** If the unitaries `U i` on `n` message
qubits and `a` ancilla qubits, used with the key distribution `p` and the ancilla state `ρa`, hide
every `n`-qubit pure state, then the key entropy `InformationTheory.shannonEntropy p` is at least
`2n` bits, and hence there are at least `2 ^ (2 * n)` keys.

Source: [M. Mosca, A. Tapp and R. de Wolf, *Private Quantum Channels and the Cost of Randomizing
Quantum Information* (Corollary 5.4)][mosca2000private]. -/
public theorem_wanted two_mul_le_shannonEntropy_of_isPrivateQuantumChannel {n a N : ℕ}
    (U : Fin N → Matrix.unitaryGroup (Qubits n × Qubits a) ℂ) (p : PMF (Fin N))
    (ρa : Matrix (Qubits a) (Qubits a) ℂ)
    (ρ0 : Matrix (Qubits n × Qubits a) (Qubits n × Qubits a) ℂ)
    (h : IsPrivateQuantumChannel {φ | IsPureState φ} U p ρa ρ0) :
    2 * (n : ℝ) ≤ InformationTheory.shannonEntropy p ∧ 2 ^ (2 * n) ≤ N

/-- **Hiding the classical basis states needs `n` bits of key.** If the unitaries `U i` on `n`
message qubits and `a` ancilla qubits, used with the key distribution `p` and the ancilla state
`ρa`, hide the `2 ^ n` classical basis states `|x⟩`, then the key entropy
`InformationTheory.shannonEntropy p` is at least `n` bits.

Source: [M. Mosca, A. Tapp and R. de Wolf, *Private Quantum Channels and the Cost of Randomizing
Quantum Information* (Theorem 5.3)][mosca2000private]. -/
public theorem_wanted le_shannonEntropy_of_isPrivateQuantumChannel_basisState {n a N : ℕ}
    (U : Fin N → Matrix.unitaryGroup (Qubits n × Qubits a) ℂ) (p : PMF (Fin N))
    (ρa : Matrix (Qubits a) (Qubits a) ℂ)
    (ρ0 : Matrix (Qubits n × Qubits a) (Qubits n × Qubits a) ℂ)
    (h : IsPrivateQuantumChannel (Set.range (basisState (n := n))) U p ρa ρ0) :
    (n : ℝ) ≤ InformationTheory.shannonEntropy p

end Cslib.Crypto.PrivateQuantumChannel
