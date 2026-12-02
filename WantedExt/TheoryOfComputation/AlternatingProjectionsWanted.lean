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
as the mixture `∑_j |⟨w | ψ_j⟩|^2 Bin(2N - 1, p_j)` (the initial state counts as
outcome `Δ`).

The Lean statement below reuses the repository's verifier API: the fixed input
register `x` rides along as a spectator (the page's setting is the case of a
fixed, e.g. empty, input, where the circuit acts on the witness and ancilla
registers only), so the page's `V` is `circuitMatrix (x.length + m + a) gs`, its
`Δ` is the projector `altMeasProjAnc` onto the range of the witness embedding
(which fixes the input basis state and the all-zero ancillas), its `Π` is
`altMeasProjAcc` (the repository's output-qubit projector `acceptProjector`
conjugated by the circuit), and its `Q` is the acceptance operator
`acceptOp x m a gs`. The page writes the ancilla count `m`; here it is `a` since
`m` is the repository's witness-qubit count. Well-formedness of every gate is
the repository's gate-basis condition for a verifier circuit, supplied
following the cited source. The side condition `0 < N` records that the page
runs a positive number of rounds (otherwise `2N - 1` is degenerate). The joint
Born-rule probability of an outcome sequence is `altMeasProb`, defined through
the unnormalized projector chain `altMeasChain`, which starts with `Π` because
the initial state `initState x m a w` already lies in `Δ`; this is the page's
convention that the initial state counts as outcome `Δ`.

Source: C. Marriott and J. Watrous, "Quantum Arthur-Merlin games",
Computational Complexity 14 (2005), 122-152 (arXiv:cs/0506068).
-/

/-- **Accepting projector of a fixed verifier.** The page's `Π`: the repository's
output-qubit projector `acceptProjector` on `|x| + m + a` qubits, conjugated by
the circuit matrix, i.e. `V† (|1⟩⟨1|_out ⊗ I) V`. -/
noncomputable def altMeasProjAcc (x : List Bool) (m a : ℕ) (gs : List QGate) :
    Matrix (Fin (2 ^ (x.length + m + a))) (Fin (2 ^ (x.length + m + a))) ℂ :=
  (circuitMatrix (x.length + m + a) gs)ᴴ * acceptProjector (x.length + m + a) *
    circuitMatrix (x.length + m + a) gs

/-- **Ancilla projector of a fixed verifier.** The page's `Δ`: the projector onto the
range of the witness embedding, i.e. `I_W ⊗ |0^a⟩⟨0^a|` (with the fixed input
basis state as a spectator). -/
noncomputable def altMeasProjAnc (x : List Bool) (m a : ℕ) :
    Matrix (Fin (2 ^ (x.length + m + a))) (Fin (2 ^ (x.length + m + a))) ℂ :=
  witnessEmbedding x m a * (witnessEmbedding x m a)ᴴ

/-- **Unnormalized state after alternating measurement outcomes.** Starting from `φ`
and reading the outcome list head-first, outcome `true` applies the current
projector and outcome `false` its complement, alternating between the two
projectors at each step. The squared norm of the result is the Born-rule joint
probability of the outcome sequence. -/
def altMeasChain {N : ℕ} (P D : Matrix (Fin N) (Fin N) ℂ) :
    List Bool → (Fin N → ℂ) → (Fin N → ℂ)
  | [], φ => φ
  | true :: ys, φ => altMeasChain D P ys (P *ᵥ φ)
  | false :: ys, φ => altMeasChain D P ys ((1 - P) *ᵥ φ)

/-- **Joint probability of alternating measurement outcomes.** The Born-rule
probability of observing the outcome sequence `y` (of length `n`) when
alternately measuring `{P, I - P}` (first) and `{D, I - D}` starting from `φ₀`:
the squared norm of the unnormalized projector chain. -/
noncomputable def altMeasProb (x : List Bool) (m a : ℕ)
    (P D : Matrix (Fin (2 ^ (x.length + m + a))) (Fin (2 ^ (x.length + m + a))) ℂ)
    (φ₀ : Fin (2 ^ (x.length + m + a)) → ℂ) (n : ℕ) (y : Fin n → Bool) : ℝ :=
  sqNorm (altMeasChain P D (List.ofFn y) φ₀)

/-- **Number of agreements in an outcome sequence.** The number of indices `i` with
`y_i = y_{i+1}`. -/
def altMeasAgreements : List Bool → ℕ
  | [] => 0
  | [_] => 0
  | a :: b :: ys => (if a == b then 1 else 0) + altMeasAgreements (b :: ys)

/-- **Alternating projections estimate the acceptance probability of a fixed
witness.** For a fixed input `x`, witness-qubit count `m`, ancilla-qubit count
`a`, number `N > 0` of rounds and a well-formed verifier gate list `gs`, every
unit witness `w` has eigenvalues `p_j ∈ [0, 1]` and an orthonormal eigenbasis
`ψ_j` of the acceptance operator `Q = acceptOp x m a gs` with
`Q = ∑_j p_j |ψ_j⟩⟨ψ_j|`, and for every `k` the Born-rule probability that the
`2N` alternating `{Π, I - Π}` / `{Δ, I - Δ}` measurements starting from
`|w⟩|0^a⟩` yield exactly `k` agreements between consecutive outcomes equals the
mixture `∑_j |⟨w | ψ_j⟩|^2 C(2N-1,k) p_j^k (1-p_j)^{2N-1-k}`.

Source: C. Marriott and J. Watrous, "Quantum Arthur-Merlin games",
Computational Complexity 14 (2005), 122-152 (arXiv:cs/0506068). -/
public theorem_wanted alternating_projections_acceptance_mixture
    (x : List Bool) (m a N : ℕ) (gs : List QGate)
    (hN : 0 < N)
    (hgs : ∀ g ∈ gs, QGateWellFormed (x.length + m + a) g)
    (w : Fin (2 ^ m) → ℂ) (hw : sqNorm w = 1) :
    ∃ (p : Fin (2 ^ m) → ℝ) (ψ : Fin (2 ^ m) → Fin (2 ^ m) → ℂ),
      (∀ i j, star (ψ i) ⬝ᵥ ψ j = if i = j then 1 else 0) ∧
      (∀ j, p j ∈ Set.Icc (0 : ℝ) 1) ∧
      acceptOp x m a gs =
        ∑ j, (p j : ℂ) • Matrix.vecMulVec (ψ j) (star (ψ j)) ∧
      ∀ k : ℕ, (∑ y ∈ Finset.univ.filter
          (fun y : Fin (2 * N) → Bool => altMeasAgreements (List.ofFn y) = k),
        altMeasProb x m a (altMeasProjAcc x m a gs) (altMeasProjAnc x m a)
          (initState x m a w) (2 * N) y) =
        ∑ j, Complex.normSq (star w ⬝ᵥ ψ j) *
          ((Nat.choose (2 * N - 1) k : ℝ) * (p j) ^ k * (1 - p j) ^ (2 * N - 1 - k))

end Cslib.Complexity.QMA.AlternatingProjectionsWanted
