/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Complexity.Karp.Color
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import CSLibExt.Complexity.NPComplete.ThreeColorabilityMonopolarDefs

/-!
# MONOPOLAR GRAPH RECOGNITION: definitions

The definitions that the statements of
`WantedExt.Complexity.NPComplete.MonopolarGraphRecognitionWanted` use, moved here so that their
proofs can import them.

INSTANCE: a graph `G = (V, E)`. QUESTION: is `G` monopolar, i.e., can `V` be partitioned into
sets `A` and `B` such that `G[A]` is edgeless and every connected component of `G[B]` is a
complete graph?

ISGCI (class `gc_1272`): "A monopolar graph is a graph `G` whose vertex set can be partitioned
into two sets `A` and `B`, such that `G[A]` is independent and the connected components of `G[B]`
are complete graphs." Monopolarity is the repository's existing predicate
`ThreeColorabilityMonopolar.IsMonopolar`: some vertex set `A` is independent (Mathlib's
`SimpleGraph.IsIndepSet`) and its complement induces a cluster graph
(`ClusterDeletion.IsClusterGraph`: any two distinct vertices joined by a walk are adjacent).
Either part may be empty.

Farrugia's Theorem 2: for additive induced-hereditary graph properties `P` and `Q` (closed under
vertex-disjoint unions and induced subgraphs) with `P ∘ Q` other than the bipartite graphs,
recognizing `P ∘ Q` (graphs whose vertices split into a part inducing a graph in `P` and a part
inducing a graph in `Q`) is NP-hard, and NP-complete when `P`- and `Q`-recognition are in NP.
Monopolar graphs are `P ∘ Q` for `P` the edgeless graphs and `Q` the disjoint unions of
complete graphs; both properties are additive, induced-hereditary and recognizable in polynomial
time, and the triangle is monopolar but not bipartite.

The graph is simple and given by an edge list on `Fin n`. Isolated vertices do not change the
answer (they can join `A`), so the binary vertex count does not make the problem succinct.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

Source:
A. Farrugia, "Vertex-partitioning into fixed additive induced-hereditary properties is
NP-hard", Electronic Journal of Combinatorics 11 (2004), #R46, doi:10.37236/1799
(arXiv:math/0306158; Theorem 2);
ISGCI (https://www.graphclasses.org/classes/gc_1272.html), class monopolar, problem
"Recognition": NP-complete, citing Farrugia.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MonopolarGraphRecognition

/-- An instance: vertex count `n` (vertices `Fin n`) and edge list. -/
abbrev MonopolarGraphRecognitionInstance := ℕ × List (ℕ × ℕ)

/-- The graph of the instance as a `SimpleGraph (Fin n)`. -/
def Graph (i : MonopolarGraphRecognitionInstance) : SimpleGraph (Fin i.1) :=
  Cslib.Complexity.Karp.edgeGraph i.1 i.2

/-- Well-formedness of an instance: the edge list describes a simple graph on `Fin n` (no
duplicate edges in either orientation, no self-loops, endpoints in range). -/
def WellFormed (i : MonopolarGraphRecognitionInstance) : Prop :=
  i.2.Nodup ∧ ∀ e ∈ i.2, e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ i.2

/-- The graph of the instance is monopolar. -/
def MonopolarGraphRecognitionFeasible (i : MonopolarGraphRecognitionInstance) : Prop :=
  ThreeColorabilityMonopolar.IsMonopolar (Graph i)

open Classical in
/-- MONOPOLAR GRAPH RECOGNITION as a decision problem over bitstrings. -/
noncomputable def monopolarGraphRecognitionDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := MonopolarGraphRecognitionInstance) x with
  | some i => decide (WellFormed i ∧ MonopolarGraphRecognitionFeasible i)
  | none => false

end MetaMathlibExt.Complexity.NPComplete.MonopolarGraphRecognition
