/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import CSLibExt.Complexity.NPComplete.DominatingSetDefs
public import CSLibExt.Complexity.NPComplete.GridGraphHamiltonianCircuitDefs

/-!
# DOMINATING SET for grid graphs: definitions

The definitions that the statements of
`WantedExt.Complexity.NPComplete.DominatingSetGridGraphsWanted` use, moved here so that their proofs
can import them.

INSTANCE: a grid graph `G = (V, E)`, that is, a finite node-induced subgraph of the infinite grid
(the graph on the points of the plane with integer coordinates in which two points are adjacent
when their distance is `1`), and a positive integer `K ≤ |V|`.
QUESTION: is there a dominating set of size `K` or less for `G`, i.e. a subset `V' ⊆ V` with
`|V'| ≤ K` such that every vertex not in `V'` is joined to at least one member of `V'`?

This is the restriction of DOMINATING SET ([GT2], `DominatingSetDefs`) to grid graphs. The grid
graph is given by its finite vertex set `V ⊆ ℤ²`, exactly as in
`GridGraphHamiltonianCircuitWanted`, whose definitions are reused: the points are listed without
repetition (`GridGraphHamiltonianCircuit.WellFormed`), an integer coordinate is a pair `(a, b)` of
naturals standing for `a - b`, vertex `u` is the `u`-th point, and the edges are
`GridGraphHamiltonianCircuit.gridEdges`, the pairs `u < v` whose points are adjacent in
MathlibExt's infinite grid `StatMech.Lattice.hypercubicLattice 2`. The question is the parent's
`DominatingSet.DominatingSetFeasible` on the instance with `|V|` vertices, the grid edges and the
bound `K` (`toDominatingSetInstance`), and `WellFormed` adds Garey and Johnson's bounds
`0 < K ≤ |V|`.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

NP-completeness is split into the two statements that `WantedExt/README.md` ("Splitting an
NP-completeness proof") describes: membership of `dominatingSetGridGraphsDec` in
`Cslib.Complexity.NP`, and a polynomial-time many-one reduction (`Cslib.Complexity.PolyManyOneRed`)
to `dominatingSetGridGraphsDec` from SAT (`Cslib.CookLevin.satDec`), which is already proved
NP-complete. `Cslib.Complexity.NPHard.of_polyManyOneRed` with the proved hardness of SAT turns the
reduction into NP-hardness, and `Cslib.Complexity.NPComplete.mk` combines it with membership into
NP-completeness.

Source:
B. N. Clark, C. J. Colbourn and D. S. Johnson, "Unit disk graphs", Discrete Mathematics
86(1-3) (1990), 165-177, doi:10.1016/0012-365X(90)90358-O;
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [GT2] DOMINATING SET.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.DominatingSetGridGraphs

open MetaMathlibExt.Complexity.NPComplete.GridGraphHamiltonianCircuit
  (GridGraphHamiltonianCircuitInstance gridEdges)

/-- An instance: the list `V` of points (each a pair of integer coordinates, each coordinate an
integer `a - b` given as the pair `(a, b)`) and the bound `K`. Vertices are positions in the
list; distinct points are checked by `WellFormed`. -/
abbrev DominatingSetGridGraphsInstance := GridGraphHamiltonianCircuitInstance × ℕ

/-- The grid graph and the bound as a DOMINATING SET instance: one vertex per position of `V`
(repeated points counted separately), the grid edges, and `K`. -/
def toDominatingSetInstance (i : DominatingSetGridGraphsInstance) :
    DominatingSet.DominatingSetInstance :=
  (i.1.length, gridEdges i.1, i.2)

/-- Well-formedness of an instance: the listed points are pairwise distinct (`V` is a set), and
`0 < K ≤ |V|`. -/
def WellFormed (i : DominatingSetGridGraphsInstance) : Prop :=
  GridGraphHamiltonianCircuit.WellFormed i.1 ∧ 0 < i.2 ∧ i.2 ≤ i.1.length

open Classical in
/-- DOMINATING SET for grid graphs as a decision problem over bitstrings. -/
noncomputable def dominatingSetGridGraphsDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := DominatingSetGridGraphsInstance) x with
  | some i =>
    decide (WellFormed i ∧ DominatingSet.DominatingSetFeasible (toDominatingSetInstance i))
  | none => false

end MetaMathlibExt.Complexity.NPComplete.DominatingSetGridGraphs
