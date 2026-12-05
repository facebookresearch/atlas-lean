/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.QMA.AcceptanceOperator

/-!
# Alternating measurements of two projectors

The ingredients of the Marriott–Watrous alternating-measurement estimator: the accepting
projector `V† (|1⟩⟨1|_out ⊗ I) V` of a verifier circuit `V`, the projector onto the fixed input
and the all-zero ancillas, the unnormalised branch vector of a sequence of alternating
measurement outcomes, its squared norm (the branch weight), and the number of agreements
between consecutive outcomes. The distribution of the agreements is deferred to
`WantedExt.TheoryOfComputation.AlternatingProjectionsWanted`.

Source: C. Marriott and J. Watrous, "Quantum Arthur-Merlin games", Computational
Complexity 14 (2005), 122-152 (arXiv:cs/0506068), Section 3.
-/

@[expose] public section

namespace Cslib.Complexity.Classes.QMA

open Cslib.Complexity.Classes
open scoped Matrix

set_option autoImplicit false

/-- **Accepting projector of a fixed verifier.** For an input `x`, `m` witness qubits, `a`
ancilla qubits and a gate list `gs` with circuit matrix `V = circuitMatrix (|x| + m + a) gs`,
this is the matrix `V† (|1⟩⟨1|_out ⊗ I) V`, the output-qubit projector `acceptProjector`
conjugated by `V`. It is an orthogonal projector when `V` is unitary, as it is for a verifier
whose gates are all well-formed. -/
noncomputable def altMeasProjAcc (x : List Bool) (m a : ℕ) (gs : List QGate) :
    Matrix (Fin (2 ^ (x.length + m + a))) (Fin (2 ^ (x.length + m + a))) ℂ :=
  (circuitMatrix (x.length + m + a) gs)ᴴ * acceptProjector (x.length + m + a) *
    circuitMatrix (x.length + m + a) gs

/-- **Input and ancilla projector of a fixed verifier.** For an input `x`, `m` witness qubits
and `a` ancilla qubits, this is `E E†` for the witness embedding `E = witnessEmbedding x m a`,
which sends a witness `w` to `|x⟩|w⟩|0^a⟩`. On the full register of `|x| + m + a` qubits it is
`|x⟩⟨x| ⊗ I_W ⊗ |0^a⟩⟨0^a|`: the projector onto the states whose input register is in `|x⟩`
and whose ancillas are all zero. For an empty input it is `I_W ⊗ |0^a⟩⟨0^a|`. -/
noncomputable def altMeasProjAnc (x : List Bool) (m a : ℕ) :
    Matrix (Fin (2 ^ (x.length + m + a))) (Fin (2 ^ (x.length + m + a))) ℂ :=
  witnessEmbedding x m a * (witnessEmbedding x m a)ᴴ

/-- **Branch vector of alternating measurement outcomes.** For matrices `P` and `D` and a
vector `φ`, read the outcome list head-first: outcome `true` applies the current matrix and
outcome `false` its complement `1 - ·`, the current matrix being `P` for the first outcome
and alternating between `P` and `D` afterwards. The result is unnormalised. When `P` and `D`
are orthogonal projectors, it is the branch of the state `φ` on which the alternating
measurements of `{P, 1 - P}` and `{D, 1 - D}` give these outcomes. -/
def altMeasChain {N : ℕ} (P D : Matrix (Fin N) (Fin N) ℂ) :
    List Bool → (Fin N → ℂ) → (Fin N → ℂ)
  | [], φ => φ
  | true :: ys, φ => altMeasChain D P ys (P *ᵥ φ)
  | false :: ys, φ => altMeasChain D P ys ((1 - P) *ᵥ φ)

/-- **Branch weight of alternating measurement outcomes.** For matrices `P` and `D`, a vector
`φ₀` on `N` qubits and an outcome sequence `y` of length `n`, this is the squared norm of the
branch vector `altMeasChain P D y φ₀`, with `P` applied first: an unnormalised branch weight.
It is the Born-rule probability of observing `y` when alternately measuring `{P, 1 - P}` and
`{D, 1 - D}`, starting from `φ₀`, only when `φ₀` is a unit vector and `P` and `D` are
orthogonal projectors. -/
noncomputable def altMeasProb {N : ℕ} (P D : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ)
    (φ₀ : Fin (2 ^ N) → ℂ) (n : ℕ) (y : Fin n → Bool) : ℝ :=
  sqNorm (altMeasChain P D (List.ofFn y) φ₀)

/-- **Number of agreements in an outcome sequence.** The number of indices `i` with
`y_i = y_{i+1}` in a list `y_0, y_1, …` of outcomes: a list of length `L ≥ 1` has `L - 1`
comparisons, and no outcome is compared with anything before the first one. -/
def altMeasAgreements : List Bool → ℕ
  | [] => 0
  | [_] => 0
  | a :: b :: ys => (if a == b then 1 else 0) + altMeasAgreements (b :: ys)

@[simp]
theorem altMeasChain_nil {N : ℕ} (P D : Matrix (Fin N) (Fin N) ℂ) (φ : Fin N → ℂ) :
    altMeasChain P D [] φ = φ :=
  rfl

@[simp]
theorem altMeasChain_true_cons {N : ℕ} (P D : Matrix (Fin N) (Fin N) ℂ) (ys : List Bool)
    (φ : Fin N → ℂ) : altMeasChain P D (true :: ys) φ = altMeasChain D P ys (P *ᵥ φ) :=
  rfl

@[simp]
theorem altMeasChain_false_cons {N : ℕ} (P D : Matrix (Fin N) (Fin N) ℂ) (ys : List Bool)
    (φ : Fin N → ℂ) :
    altMeasChain P D (false :: ys) φ = altMeasChain D P ys ((1 - P) *ᵥ φ) :=
  rfl

end Cslib.Complexity.Classes.QMA
