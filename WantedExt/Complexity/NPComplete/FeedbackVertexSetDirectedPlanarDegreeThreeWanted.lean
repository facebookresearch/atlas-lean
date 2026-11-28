/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# FEEDBACK VERTEX SET (planar digraphs with in- and out-degree at most 3) is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT7] FEEDBACK VERTEX SET,
pp. 191-192 (comment: "Remains NP-complete [...] for planar digraphs with no in- or out-degree
exceeding 3 [Garey and Johnson, ——]", unpublished);
T. Bai, Y. Cao and M. Xiao, "Feedback set problems on bounded-degree (planar) graphs",
arXiv:2605.11407 (2026), Theorem 8 (planar digraphs with in- and out-degree at most 2).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.Complexity.Karp.Color
public import MathlibExt.Combinatorics.SimpleGraph.Planarity
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import WantedExt.Complexity.NPComplete.FeedbackVertexSetDirectedDegreeTwoWanted

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetDirectedPlanarDegreeThree

open FeedbackVertexSetDirectedDegreeTwo (FeedbackVertexSetDirectedInstance SimpleArcs
  DegreeAtMost FeedbackVertexSetDirectedFeasible)

/-!
# FEEDBACK VERTEX SET (planar digraphs with in- and out-degree at most 3) is NP-complete

INSTANCE: a directed graph `G = (V, A)` that is planar and in which no vertex has in-degree or
out-degree exceeding 3, and a positive integer `K ≤ |V|`.
QUESTION: is there a subset `V' ⊆ V` with `|V'| ≤ K` such that `V'` contains at least one vertex
from every directed cycle in `G`?

The instance type, the digraph conditions (`SimpleArcs`: no loops or multiple arcs; opposite
arcs allowed), the degree bound (`DegreeAtMost`) and the question
(`FeedbackVertexSetDirectedFeasible`, whose directed cycles are MathlibExt's
`SimpleGraph.IsDirectedCycle`) are those of `FeedbackVertexSetDirectedDegreeTwoWanted`,
reused unchanged; this module bounds the degrees by 3 instead of 2 and adds planarity. A
digraph is planar when its underlying undirected graph is, so planarity is the shared
MathlibExt predicate `SimpleGraph.IsPlanar` applied to `Cslib.Complexity.Karp.edgeGraph n A`,
the simple graph joining `u` and `v` when either arc is present, as in
`PlanarDegreeTwoDirectedHamiltonianCircuitWanted`.

Bai, Cao and Xiao prove NP-completeness already for planar digraphs with in- and out-degree
at most 2, which are among the instances here.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

NP-completeness is stated in the same form as the proved results in
`CSLibExt.Computability.Complexity.Karp`: membership in
`MetaMathlibExt.ComplexityTheory.NP`, plus a polynomial-time many-one
reduction from every language in `NP`
(`Cslib.CookLevin.PolyManyOneRed`).
-/

/-- The underlying undirected simple graph: `u` and `v` are adjacent when `u ≠ v` and `u → v`
or `v → u` is an arc. -/
def UnderlyingGraph (i : FeedbackVertexSetDirectedInstance) : SimpleGraph (Fin i.1) :=
  Cslib.Complexity.Karp.edgeGraph i.1 i.2.1

/-- Well-formedness of an instance: the digraph has no loops or multiple arcs, its underlying
graph is planar, every vertex has in-degree and out-degree at most 3, and `0 < K ≤ |V|`. -/
def WellFormed (i : FeedbackVertexSetDirectedInstance) : Prop :=
  SimpleArcs i ∧ (UnderlyingGraph i).IsPlanar ∧ DegreeAtMost i 3 ∧ 0 < i.2.2 ∧ i.2.2 ≤ i.1

open Classical in
/-- FEEDBACK VERTEX SET on planar digraphs with in- and out-degree at most 3, as a decision
problem over bitstrings. -/
noncomputable def feedbackVertexSetDirectedPlanarDegreeThreeDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := FeedbackVertexSetDirectedInstance) x with
  | some i => decide (WellFormed i ∧ FeedbackVertexSetDirectedFeasible i)
  | none => false

/-- **FEEDBACK VERTEX SET belongs to NP on planar digraphs with in- and out-degree at most 3.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem_wanted feedbackVertexSetDirectedPlanarDegreeThree_mem_NP :
    feedbackVertexSetDirectedPlanarDegreeThreeDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to FEEDBACK VERTEX SET on planar digraphs with in- and out-degree at most 3.**
The reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT7], comment; Bai, Cao and Xiao
(2026), Theorem 8. -/
public theorem_wanted satDec_polyManyOneRed_feedbackVertexSetDirectedPlanarDegreeThree :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec feedbackVertexSetDirectedPlanarDegreeThreeDec

end MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetDirectedPlanarDegreeThree
