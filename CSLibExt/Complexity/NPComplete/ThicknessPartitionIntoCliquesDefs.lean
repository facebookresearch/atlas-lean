/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import CSLibExt.Complexity.NPComplete.GraphThicknessDefs
public import CSLibExt.Complexity.NPComplete.PartitionIntoCliquesDefs

/-!
# PARTITION INTO CLIQUES for graphs of thickness at most k: definitions

The definitions that the statements of
`WantedExt.Complexity.NPComplete.ThicknessPartitionIntoCliquesWanted` use, moved here so that their
proofs can import them.

Fix `k`. INSTANCE: a graph `G = (V, E)` of thickness at most `k` and a positive integer
`K ≤ |V|`. QUESTION: can `V` be partitioned into at most `K` disjoint sets each of which induces
a clique?

This is PARTITION INTO CLIQUES ([GT15], `PartitionIntoCliquesDefs`) restricted to graphs of
thickness at most `k`. Planar graphs are exactly the graphs of thickness at most `1`, and Cerioli et
al. (2008) prove PARTITION INTO CLIQUES NP-complete already for planar cubic graphs (the
repository's `PartitionIntoCliquesCubicPlanarWanted`). A planar graph has thickness at most `k` for
every `k ≥ 1` (put every edge in one class), so the problem is NP-complete for every fixed `k ≥ 1`,
which the statements of `ThicknessPartitionIntoCliquesWanted` state (one decision problem per `k`).
Johnson's Table 1 records the planar and the thickness-`k` entries (`k` fixed) as NP-complete.

The instance, its well-formedness (simple edge list, `0 < K ≤ |V|`) and the question are those of
`PartitionIntoCliquesDefs` (`PartitionIntoCliques.PartitionIntoCliquesInstance`;
`PartitionIntoCliques.PartitionIntoCliquesFeasible`: for some `k' ≤ K`, a map to `Fin k'` whose
blocks are cliques, Mathlib's `SimpleGraph.IsClique`).

Thickness: a graph has thickness at most `k` when its edges can be partitioned into `k` classes
each spanning a planar subgraph on all the vertices. This is the question of `GraphThicknessDefs`
(GRAPH THICKNESS, Mansfield 1983) for the bound `k`, reused unchanged as
`GraphThickness.GraphThicknessFeasible (n, E, k)`: a map `f` from the edges to `Fin k` whose classes
`GraphThickness.edgeClass` each give a graph satisfying the shared planarity predicate
`SimpleGraph.IsPlanar` (a crossing-free straight-line drawing; by Fáry's theorem, planarity of
finite simple graphs).

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT15] PARTITION INTO CLIQUES;
M. R. Cerioli, L. Faria, T. O. Ferreira, C. A. J. Martinhon, F. Protti and B. Reed,
"Partition into cliques for cubic graphs: Planar case, complexity and approximation", Discrete
Applied Mathematics 156(12) (2008), 2270-2278, doi:10.1016/j.dam.2007.10.015 (NP-complete for
planar cubic graphs);
D. S. Johnson, "The NP-completeness column: an ongoing guide", J. Algorithms 6 (1985), 434-451,
doi:10.1016/0196-6774(85)90012-4, Table 1 (PARTITION INTO CLIQUES on planar and on thickness-`k`
graphs: NP-complete, citing F. Berman, D. S. Johnson, F. T. Leighton, P. W. Shor and L. Snyder,
"Generalized planar matching", manuscript, 1985).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ThicknessPartitionIntoCliques

/-- Well-formedness of an instance for the thickness bound `k`: a well-formed PARTITION INTO CLIQUES
instance (a simple edge list on `0, ..., n - 1` and `0 < K ≤ n`) whose graph has thickness at most
`k`. -/
def WellFormed (k : ℕ) (i : PartitionIntoCliques.PartitionIntoCliquesInstance) : Prop :=
  PartitionIntoCliques.WellFormed i ∧ GraphThickness.GraphThicknessFeasible (i.1, i.2.1, k)

open Classical in
/-- PARTITION INTO CLIQUES for graphs of thickness at most `k`, as a decision problem over
bitstrings. -/
noncomputable def thicknessPartitionIntoCliquesDec (k : ℕ) :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := PartitionIntoCliques.PartitionIntoCliquesInstance) x with
  | some i => decide (WellFormed k i ∧ PartitionIntoCliques.PartitionIntoCliquesFeasible i)
  | none => false

end MetaMathlibExt.Complexity.NPComplete.ThicknessPartitionIntoCliques
