/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Alternating projections estimate the acceptance probability of a fixed witness
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.QMA.AlternatingMeasurement
public import CSLibExt.Computability.Complexity.QMA.Definitions

@[expose] public section

namespace Cslib.Complexity.QMA.AlternatingProjectionsWanted

open Cslib.Complexity.Classes
open Cslib.Complexity.Classes.QMA
open MetaMathlibExt.ComplexityTheory
open scoped BigOperators Matrix

/-!
# Alternating projections estimate the acceptance probability of a fixed witness

Let `V` be a verifier circuit acting on a witness register `W` of `m` qubits and an
ancilla register of `a` qubits initialized to `|0^a⟩`, let
`Δ = I_W ⊗ |0^a⟩⟨0^a|` and `Π = V† (|1⟩⟨1|_out ⊗ I) V`, and let
`Q = (I ⊗ ⟨0^a|) Π (I ⊗ |0^a⟩)` on `W` with spectral decomposition
`Q = ∑_j p_j |ψ_j⟩⟨ψ_j|`. Starting from `|w⟩|0^a⟩` and alternately measuring
`{Π, I - Π}` and `{Δ, I - Δ}` for `N` rounds produces outcomes `y_1, …, y_{2N}`
such that the number of indices `i ≤ 2N - 1` with `y_i = y_{i+1}` is distributed
as the mixture `∑_j |⟨w | ψ_j⟩|^2 Bin(2N - 1, p_j)`; here `N ≥ 1`, and the initial
`Δ` outcome is known but is not counted.

The Lean statement below reuses the repository's verifier API, with a fixed input
`x`: the register of `|x| + m + a` qubits starts with the input register in the
basis state `|x⟩`, which the circuit may change like any other qubit. The page's
`V` is `circuitMatrix (x.length + m + a) gs`, its `Π` is `altMeasProjAcc` (the
repository's output-qubit projector `acceptProjector` conjugated by the circuit),
and its `Δ` is `altMeasProjAnc`, the projector `|x⟩⟨x| ⊗ I_W ⊗ |0^a⟩⟨0^a|` onto
the input `|x⟩` and the all-zero ancillas; with an empty input this is the
page's two-register `Δ = I_W ⊗ |0^a⟩⟨0^a|`. Its `Q` is the acceptance operator
`acceptOp x m a gs`. The page writes the ancilla count `m`; here it is `a` since
`m` is the repository's witness-qubit count. Well-formedness of every gate is
the repository's gate-basis condition for a verifier circuit, supplied
following the cited source; it makes `Π` and `Δ` orthogonal projectors. The side
condition `0 < N` records that the page runs a positive number of rounds
(otherwise `2N - 1` is degenerate). The branch weight `altMeasProb` of an outcome
sequence is the squared norm of the unnormalised branch vector `altMeasChain`,
which starts with `Π` because the initial state `initState x m a w` already lies
in `Δ`; the agreements counted are those among the `2N` measured outcomes, so the
known initial `Δ` outcome is not counted. For a unit witness and these projectors
the weight is the Born-rule joint probability of the outcomes.

Source: C. Marriott and J. Watrous, "Quantum Arthur-Merlin games",
Computational Complexity 14 (2005), 122-152 (arXiv:cs/0506068).
-/

/-- **Alternating projections estimate the acceptance probability of a fixed
witness.** For a fixed input `x`, witness-qubit count `m`, ancilla-qubit count
`a`, number `N > 0` of rounds and a well-formed verifier gate list `gs`, let
`Q = acceptOp x m a gs = ∑_j p_j |ψ_j⟩⟨ψ_j|` be a given spectral decomposition of
the acceptance operator, with real `p_j` and an orthonormal basis `ψ_j`. Such a
decomposition exists by the spectral theorem, as `Q` is positive semidefinite
(`acceptOp_posSemidef`). Then every `p_j` lies in `[0, 1]`, and for every unit
witness `w` and every `k` the probability that the `2N` alternating
`{Π, I - Π}` / `{Δ, I - Δ}` measurements starting from `|x⟩|w⟩|0^a⟩` yield
exactly `k` agreements between consecutive outcomes equals the mixture
`∑_j |⟨w | ψ_j⟩|^2 C(2N-1,k) p_j^k (1-p_j)^{2N-1-k}`.

Source: C. Marriott and J. Watrous, "Quantum Arthur-Merlin games",
Computational Complexity 14 (2005), 122-152 (arXiv:cs/0506068). -/
public theorem_wanted alternating_projections_acceptance_mixture
    (x : List Bool) (m a N : ℕ) (gs : List QGate)
    (hN : 0 < N)
    (hgs : ∀ g ∈ gs, QGateWellFormed (x.length + m + a) g)
    (p : Fin (2 ^ m) → ℝ) (ψ : Fin (2 ^ m) → Fin (2 ^ m) → ℂ)
    (hψ : ∀ i j, star (ψ i) ⬝ᵥ ψ j = if i = j then 1 else 0)
    (hQ : acceptOp x m a gs = ∑ j, (p j : ℂ) • Matrix.vecMulVec (ψ j) (star (ψ j))) :
    (∀ j, p j ∈ Set.Icc (0 : ℝ) 1) ∧
    ∀ w : Fin (2 ^ m) → ℂ, sqNorm w = 1 →
      ∀ k : ℕ, (∑ y ∈ Finset.univ.filter
          (fun y : Fin (2 * N) → Bool => altMeasAgreements (List.ofFn y) = k),
        altMeasProb (altMeasProjAcc x m a gs) (altMeasProjAnc x m a)
          (initState x m a w) (2 * N) y) =
        ∑ j, Complex.normSq (star w ⬝ᵥ ψ j) *
          ((Nat.choose (2 * N - 1) k : ℝ) * (p j) ^ k * (1 - p j) ^ (2 * N - 1 - k))

end Cslib.Complexity.QMA.AlternatingProjectionsWanted
