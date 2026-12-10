/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Coding.PauliGroup
public import CSLibExt.TheoryOfComputation.StabilizerGroup
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.LinearAlgebra.Basis.Defs
public import QuantumInfo.States.Pure.Braket

/-!
# Graph states as stabilizer states

Wanted statement: for a finite simple graph `G` on `n` qubits, the correlation operators
`K_a = X_a ∏_{b ∈ N_a} Z_b` commute pairwise, are independent, and generate a stabilizer group
of order `2 ^ n` whose chosen normalized stabilizer state is the graph state `|G⟩`, the chosen
normalized joint `+1` eigenvector; the tableau is `(I ∣ Γ)` written by rows.
Equivalently `|G⟩ = ∏_{{a, b} ∈ E} CZ_ab |+⟩^{⊗ n}`. The vectors `Z^μ |G⟩`, indexed by
`μ ∈ F₂ⁿ`, form a basis of joint eigenvectors; the eigenvalue of `K_a` on the vector labelled
by `μ` is `(-1)^{μ_a}`.
-/

@[expose] public section

open scoped Matrix
open Cslib.CodingTheory
open Cslib.StabilizerGroupWanted

namespace WantedExt.QuantumInformation.GraphStateWanted

/-- **Correlation operator `K_a` of a graph state.** For a finite simple graph `G` on the qubits
`Fin n` and a vertex `a`, the operator `K_a = X_a ∏_{b ∈ N_a} Z_b`, as an element of the
`n`-qubit Pauli group (`Cslib.CodingTheory.PauliGroup`): `X` on qubit `a` and `Z` on exactly
the neighbours of `a`. The `x`-part is the `a`-th row of the identity matrix and the `z`-part
the `a`-th row of the adjacency matrix, so the tableau with these rows is `(I ∣ Γ)` written by
rows. -/
def graphCorr {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (a : Fin n) :
    PauliGroup n :=
  ⟨0, Pi.single a 1, fun b => if G.Adj a b then 1 else 0⟩

/-- **Stabilizer tableau of a graph state.** The tableau whose rows are the correlation
operators `graphCorr G a`: `(I ∣ Γ)` written by rows, with `Γ` the adjacency matrix. -/
def graphTableau {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    StabilizerTableau n :=
  ⟨graphCorr G⟩

/-- **Product of controlled-`Z` gates over the edges.** The diagonal operator on `n` qubits with
entry `(-1) ^ (∑_{a < b, G.Adj a b} v_a v_b)` at the basis state `|v⟩`: one controlled-`Z` gate
per unordered edge of `G`, contributing `(-1) ^ (v_a v_b)` each. -/
noncomputable def graphCZ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ :=
  Matrix.of fun u v =>
    if u = v then
      (-1 : ℂ) ^ (∑ p ∈ Finset.univ.filter
        (fun p : Fin n × Fin n => p.1 < p.2 ∧ G.Adj p.1 p.2),
        (u p.1).val * (u p.2).val)
    else 0

/-- **Graph state.** For a finite simple graph `G` on the qubits `Fin n`, the vector
`|G⟩ = ∏_{{a, b} ∈ E} CZ_ab |+⟩^{⊗ n}`: the product `graphCZ G` of one controlled-`Z` gate per
edge applied to `|+⟩^{⊗ n}`, the uniform superposition over `Fin n → ZMod 2`
(`uniform_superposition`), with every amplitude `1 / √2 ^ n`. -/
noncomputable def graphStateVec {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (Fin n → ZMod 2) → ℂ :=
  graphCZ G *ᵥ (uniform_superposition (d := Fin n → ZMod 2)).vec

/-- **A `Z`-flip of the graph state.** For `μ : F₂ⁿ`, the vector `Z^μ |G⟩` obtained by applying
the phase flips `∏_a Z_a ^ μ_a` (the Pauli element `⟨0, 0, μ⟩`) to the graph state. -/
noncomputable def graphZFlipVec {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (μ : Fin n → ZMod 2) : (Fin n → ZMod 2) → ℂ :=
  PauliGroup.toMatrix ⟨0, 0, μ⟩ *ᵥ graphStateVec G

/-- **Graph states are stabilizer states.** Let `G` be a finite simple graph on the `n` qubits
`Fin n`, with neighbourhoods `N_a = {b | G.Adj a b}`. For each vertex `a`, the correlation
operator `K_a = X_a ∏_{b ∈ N_a} Z_b` (`graphCorr G a`) is an element of the `n`-qubit Pauli
group, and the stabilizer tableau with rows `K_a` (`graphTableau G`) is `(I ∣ Γ)` written by
rows, with `Γ` the adjacency matrix (a definitional unfolding of `graphTableau`). The `K_a`
square to `1`, commute pairwise, and their binary vectors are linearly independent; hence they
generate a stabilizer group (`IsStabilizerGroup`) of order `2 ^ n`, whose joint `+1` eigenspace
is the state space of the tableau. The graph state `|G⟩` (`graphStateVec G`), equivalently the
product `∏_{{a, b} ∈ E} CZ_ab` of one controlled-`Z` gate per edge applied to `|+⟩^{⊗ n}`
(`graphCZ G` applied to `uniform_superposition`), is its chosen normalized stabilizer state (`IsStabilizerState`),
the chosen normalized joint `+1` eigenvector of all `K_a`. The vectors `Z^μ |G⟩`
(`graphZFlipVec G μ`), indexed by `μ ∈ F₂ⁿ`, form a basis of joint eigenvectors; the eigenvalue
of `K_a` on the vector labelled by `μ` is `(-1) ^ μ_a`. Finiteness `|V| = n` is built in by
indexing the qubits by `Fin n`.

Source: M. Hein, J. Eisert and H. J. Briegel, *Multiparty entanglement in graph states*, Phys. Rev.
A 69 (2004), 062311, [arXiv:quant-ph/0307130](https://arxiv.org/abs/quant-ph/0307130), §II.B,
equations (5)–(10) and the text following (7) on the joint eigenbasis.

Source: M. Van den Nest, J. Dehaene and B. De Moor, *Graphical description of the action of local
Clifford transformations on graph states*, Phys. Rev. A 69 (2004), 022316,
[arXiv:quant-ph/0308151](https://arxiv.org/abs/quant-ph/0308151), §§II.A–B (stabilizer generators
and column convention). -/
theorem_wanted graphState_stabilizer {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (∀ a, (graphTableau G).row a = ⟨0, Pi.single a 1, fun b => if G.Adj a b then 1 else 0⟩)
      ∧ (∀ a, graphCorr G a * graphCorr G a = 1)
      ∧ (∀ a b, Commute (graphCorr G a) (graphCorr G b))
      ∧ LinearIndependent (ZMod 2) (fun a => (graphCorr G a).vec)
      ∧ IsStabilizerGroup (Subgroup.closure (Set.range (graphCorr G)))
      ∧ Nat.card ↥(Subgroup.closure (Set.range (graphCorr G))) = 2 ^ n
      ∧ (graphTableau G).stateSpace
        = stabilizerCodeSpace (Subgroup.closure (Set.range (graphCorr G)))
      ∧ IsStabilizerState (Subgroup.closure (Set.range (graphCorr G))) (graphStateVec G)
      ∧ (∀ μ a, (graphCorr G a).toMatrix *ᵥ graphZFlipVec G μ
        = (-1 : ℂ) ^ (μ a).val • graphZFlipVec G μ)
      ∧ ∃ B : Module.Basis (Fin n → ZMod 2) ℂ ((Fin n → ZMod 2) → ℂ),
        ∀ μ, B μ = graphZFlipVec G μ

end WantedExt.QuantumInformation.GraphStateWanted
