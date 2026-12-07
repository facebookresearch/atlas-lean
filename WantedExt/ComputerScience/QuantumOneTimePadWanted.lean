/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.Protocols.PerfectSecrecy.FiniteUniformCharacterizations
public import MathlibExt.Quantum.PauliXZ
public import Mathlib.Analysis.Complex.Order
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace

@[expose] public section

namespace Cslib.Crypto.QuantumOneTimePad

open MathlibExt.Quantum.PauliXZ
open scoped Matrix ComplexOrder

/-- The ciphertext density matrix averaged over the uniform pair of independent
`n`-bit keys, each represented by `Fin n → ZMod 2`. -/
noncomputable def averageCiphertext {n : ℕ}
    (ρ : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ) :
    Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ :=
  ((4 : ℂ) ^ n)⁻¹ • ∑ a : Fin n → ZMod 2, ∑ b : Fin n → ZMod 2,
    pauliXZ a b * ρ * (pauliXZ a b)ᴴ

/-- **The quantum one-time pad.** For every `n`-qubit density operator `ρ`, encryption
with the shared uniform key `(a, b)` is `X^a Z^b ρ (X^a Z^b)†`, using the computational
basis indexed by `n`-bit strings. Decryption by conjugation with `(X^a Z^b)†` recovers
`ρ` for every key. Averaging the ciphertext over all `4^n` keys gives the maximally
mixed density matrix `I / 2^n`, so this average is the same for every plaintext density
operator: the scheme is a private quantum channel.

Density operators are positive-semidefinite complex matrices with trace one, including
mixed states. The key is sampled independently of the plaintext; its uniform average
is `averageCiphertext`. Secrecy concerns the averaged quantum state.

Source: Andris Ambainis, Michele Mosca, Alain Tapp, and Ronald de Wolf,
“Private Quantum Channels”, 41st Annual Symposium on Foundations of Computer Science
(FOCS 2000), 2000. -/
theorem_wanted quantumOneTimePad (n : ℕ)
    (ρ : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ)
    (hρ : ρ.PosSemidef) (htrace : ρ.trace = 1) :
    (∀ a b : Fin n → ZMod 2,
      (pauliXZ a b)ᴴ * (pauliXZ a b * ρ * (pauliXZ a b)ᴴ) * pauliXZ a b = ρ) ∧
    averageCiphertext ρ = ((2 : ℂ) ^ n)⁻¹ • 1 ∧
    (∀ σ : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ,
      σ.PosSemidef → σ.trace = 1 → averageCiphertext ρ = averageCiphertext σ)

end Cslib.Crypto.QuantumOneTimePad

end
