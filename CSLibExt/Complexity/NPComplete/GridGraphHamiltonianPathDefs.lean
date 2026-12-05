/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import CSLibExt.Complexity.NPComplete.GridGraphHamiltonianCircuitDefs
public import CSLibExt.Complexity.NPComplete.HamiltonianPathUndirectedDefs

/-!
# HAMILTONIAN PATH IN GRID GRAPHS: definitions

The definitions that the statements of
`WantedExt.Complexity.NPComplete.GridGraphHamiltonianPathWanted` use, moved here so that their
proofs can import them.

INSTANCE: a finite nonempty set `V` of points of `ℤ²`; the grid graph `G` on `V` has an edge
between two points exactly when they are at Euclidean distance `1`.
QUESTION: does `G` contain a Hamiltonian path, i.e. a simple path through every vertex (the
endpoints are not specified)?

A grid graph is a finite node-induced subgraph of the infinite grid (Itai, Papadimitriou and
Szwarcfiter). The instance, its well-formedness and the grid graph are those of
`WantedExt.Complexity.NPComplete.GridGraphHamiltonianCircuitWanted`: the listed points of `ℤ²`,
pairwise distinct, and `GridGraphHamiltonianCircuit.toHamiltonianInstance`, the graph on the
points whose edges join points at distance `1` (adjacency in MathlibExt's
`StatMech.Lattice.hypercubicLattice 2`). The question is HAMILTONIAN PATH
(`HamiltonianPathUndirectedWanted`, [GT39]) on that graph: its `WellFormed` (at least one
vertex; the grid edge list is always simple) and `HamiltonianPathUndirectedFeasible` are reused
unchanged.

Itai, Papadimitriou and Szwarcfiter: "the Hamilton path (and circuit) problem for general grid
graphs is shown to be NP-complete".

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

NP-completeness is split into the two statements that `WantedExt/README.md` ("Splitting an
NP-completeness proof") describes: membership of `gridGraphHamiltonianPathDec` in
`Cslib.Complexity.NP`, and a polynomial-time many-one reduction (`Cslib.Complexity.PolyManyOneRed`)
to `gridGraphHamiltonianPathDec` from SAT (`Cslib.CookLevin.satDec`), which is already proved
NP-complete. `Cslib.Complexity.NPHard.of_polyManyOneRed` with the proved hardness of SAT turns the
reduction into NP-hardness, and `Cslib.Complexity.NPComplete.mk` combines it with membership into
NP-completeness.

Source:
A. Itai, C. H. Papadimitriou and J. L. Szwarcfiter, "Hamilton paths in grid graphs", SIAM
Journal on Computing 11 (1982), 676-686, doi:10.1137/0211056;
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT39] HAMILTONIAN PATH (the parent
problem);
ISGCI, *Information System on Graph Classes and their Inclusions*, class `gc_1057` (grid graph),
problem Hamiltonian path: NP-complete (Itai, Papadimitriou and Szwarcfiter 1982).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.GridGraphHamiltonianPath

open MetaMathlibExt.Complexity.NPComplete.GridGraphHamiltonianCircuit
  (GridGraphHamiltonianCircuitInstance toHamiltonianInstance)
open MetaMathlibExt.Complexity.NPComplete.HamiltonianPathUndirected
  (HamiltonianPathUndirectedFeasible)

/-- Well-formedness of an instance: the listed points are pairwise distinct, and the grid graph
is a well-formed HAMILTONIAN PATH instance (at least one point). -/
def WellFormed (i : GridGraphHamiltonianCircuitInstance) : Prop :=
  GridGraphHamiltonianCircuit.WellFormed i ∧
    HamiltonianPathUndirected.WellFormed (toHamiltonianInstance i)

open Classical in
/-- HAMILTONIAN PATH IN GRID GRAPHS as a decision problem over bitstrings. -/
noncomputable def gridGraphHamiltonianPathDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := GridGraphHamiltonianCircuitInstance) x with
  | some i => decide (WellFormed i ∧ HamiltonianPathUndirectedFeasible (toHamiltonianInstance i))
  | none => false

end MetaMathlibExt.Complexity.NPComplete.GridGraphHamiltonianPath
