/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import CSLibExt.Computability.Complexity.Karp.Color
public import MathlibExt.Combinatorics.SimpleGraph.Lattice.HypercubicLattice
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Copy

/-!
# UNIT-LENGTH TREE EMBEDDING IN THE GRID: definitions

The definitions that the statements of
`WantedExt.Complexity.NPComplete.UnitLengthTreeGridEmbeddingWanted` use, moved here so that their
proofs can import them.

INSTANCE: a tree `T`. QUESTION: can `T` be embedded in the infinite square grid with all edges
of unit length, that is, is `T` isomorphic to a subgraph of the grid (a *partial grid graph*)?

The infinite square grid is MathlibExt's `StatMech.Lattice.hypercubicLattice 2`, on the sites
`Fin 2 → ℤ`, two sites adjacent when their `ℓ¹` distance is one (unit-length horizontal or
vertical segments). "Isomorphic to a subgraph", not necessarily induced, is Mathlib's
`SimpleGraph.IsContained`: an injective placement of the vertices on grid points that sends
every edge of `T` to a grid edge. "Tree" is Mathlib's `SimpleGraph.IsTree` and is part of the
instance class, so it sits in `WellFormed`.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

Source:
S. N. Bhatt and S. S. Cosmadakis, "The complexity of minimizing wire lengths in VLSI
layouts", Information Processing Letters 25 (1987), 263-267,
doi:10.1016/0020-0190(87)90173-6;
V. G. P. de Sá, G. D. da Fonseca, R. C. S. Machado and C. M. H. de Figueiredo,
"Complexity dichotomy on partial grid recognition", Theoretical Computer Science 412 (2011),
2370-2379, doi:10.1016/j.tcs.2011.01.018.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.UnitLengthTreeGridEmbedding

/-- An instance: vertex count `n` (vertices `Fin n`) and edge list. -/
abbrev UnitLengthTreeGridEmbeddingInstance := ℕ × List (ℕ × ℕ)

/-- The graph of the instance as a `SimpleGraph (Fin n)`. -/
def Graph (i : UnitLengthTreeGridEmbeddingInstance) : SimpleGraph (Fin i.1) :=
  Cslib.Complexity.Karp.edgeGraph i.1 i.2

/-- Well-formedness of an instance: the edge list describes a simple graph on `Fin n` (no
duplicate edges in either orientation, no self-loops, endpoints in range), and that graph is a
tree. -/
def WellFormed (i : UnitLengthTreeGridEmbeddingInstance) : Prop :=
  (i.2.Nodup ∧ ∀ e ∈ i.2, e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ i.2) ∧
    (Graph i).IsTree

/-- The tree is a subgraph of the infinite square grid: it is contained in
`hypercubicLattice 2`. -/
def UnitLengthTreeGridEmbeddingFeasible (i : UnitLengthTreeGridEmbeddingInstance) : Prop :=
  (Graph i).IsContained (StatMech.Lattice.hypercubicLattice 2)

open Classical in
/-- UNIT-LENGTH TREE EMBEDDING IN THE GRID as a decision problem over bitstrings. -/
noncomputable def unitLengthTreeGridEmbeddingDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := UnitLengthTreeGridEmbeddingInstance) x with
  | some i => decide (WellFormed i ∧ UnitLengthTreeGridEmbeddingFeasible i)
  | none => false

end MetaMathlibExt.Complexity.NPComplete.UnitLengthTreeGridEmbedding
