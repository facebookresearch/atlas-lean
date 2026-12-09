/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import PhyslibExt.QuantumInfo.Channels
public import CSLibExt.QuantumInformation.PauliExpansion
public import MathlibExt.Analysis.CStarAlgebra.CompletelyPositiveMap.Kraus

/-!
# The Pauli twirl of a channel is a Pauli channel

Wanted statement: averaging the conjugates `Q Λ(Q ρ Q) Q` of an `n`-qubit channel `Λ` over all
`4 ^ n` Hermitian Pauli strings `Q` gives the Pauli channel `ρ ↦ ∑_P p_P P ρ P`, where the
probabilities are `p_P = ∑_l |α_{l,P}|²` and `α_{l,P}` are the Pauli expansion coefficients of the
Kraus operators of `Λ`.
-/

@[expose] public section

open MathlibExt.Quantum.PauliExpansion

namespace WantedExt.QuantumInformation

/-- **The Pauli twirl of a channel is a Pauli channel.** Let `Λ` be a quantum channel (a
`CPTPMap`) on `n` qubits, with basis states indexed by bitstrings `Fin n → ZMod 2`. Suppose `Λ` has
Kraus operators `A l`, so `Λ(ρ) = ∑ l, A l * ρ * (A l)ᴴ`, and expand each `A l` in the Hermitian
Pauli basis `{I, X, Y, Z}^{⊗ n}`, which is `hermPauli a b`. The coefficients are
`α_{l,(a,b)} = pauliCoeff (A l) a b`. Then the Pauli twirl
`Λ_tw(ρ) = 4⁻ⁿ ∑_Q Q Λ(Q ρ Q) Q`, where `Q` runs over all `4 ^ n` strings `hermPauli c d`, equals
`∑_P p_P P ρ P` with `p_P = ∑_l |α_{l,P}|²`. The weights `p_P` are nonnegative and sum to `1`, so
the twirl is a Pauli channel. The cross terms `P ρ P'` with `P ≠ P'` cancel because
`Q P Q = (-1)^{ω(P,Q)} P` for the symplectic product `ω`.

Source: C. Dankert, R. Cleve, J. Emerson and E. Livine, *Exact and approximate unitary 2-designs
and their application to fidelity estimation*, Phys. Rev. A 80 (2009), 012304,
arXiv:quant-ph/0606161. See equation (7), the `μ`-twirl, and the computation before equation (10):
the `P_n`-twirl of `X ↦ A X B` is `X ↦ ∑_a α_a β_a P_a X P_a`. -/
theorem_wanted pauliTwirl_eq_pauliChannel {n : ℕ} {r : Type*} [Fintype r]
    (Λ : CPTPMap (Fin n → ZMod 2) (Fin n → ZMod 2))
    (A : r → Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ)
    (hΛ : Λ.map = CompletelyPositiveMap.krausLinearMap A) :
    (∀ ρ : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ,
        (1 / 4 ^ n : ℂ) • ∑ c, ∑ d,
            hermPauli c d * Λ.map (hermPauli c d * ρ * hermPauli c d) * hermPauli c d =
          ∑ a, ∑ b, ((∑ l, ‖pauliCoeff (A l) a b‖ ^ 2 : ℝ) : ℂ) •
            (hermPauli a b * ρ * hermPauli a b)) ∧
      (∀ a b, 0 ≤ ∑ l, ‖pauliCoeff (A l) a b‖ ^ 2) ∧
      ∑ a, ∑ b, ∑ l, ‖pauliCoeff (A l) a b‖ ^ 2 = 1

end WantedExt.QuantumInformation
