/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.SimpleGraph.EdgeIndexedMultigraph
public import MathlibExt.Combinatorics.Optimization.ConstrainedForest
public import Mathlib.Data.Multiset.Fintype
public import Mathlib.Algebra.BigOperators.Ring.Nat
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

@[expose] public section

namespace MathlibExt.Combinatorics.Optimization.TJoin

open SimpleGraph (EdgeIndexedMultigraph)
open MathlibExt.Combinatorics.Optimization.ConstrainedForest (cutEdges)

/-- The multigraph of a multiset of edges, with a separate identity for each occurrence. -/
def multisetGraph {V E : Type*} [DecidableEq E] (M : EdgeIndexedMultigraph V E)
    (J : Multiset E) : EdgeIndexedMultigraph V J where
  ends e := M.ends (e : E)
  loopless e v := M.loopless (e : E) v

/-- The vertices of odd degree in a finite edge-indexed multigraph. -/
noncomputable def oddDegreeVertices {V E : Type*} [Fintype V] [Finite E]
    (M : EdgeIndexedMultigraph V E) : Finset V := by
  classical
  exact Finset.univ.filter fun v => Odd (M.degree v)

/-- The odd-degree vertices form an even set, by the multigraph handshake lemma. -/
theorem even_card_oddDegreeVertices {V E : Type*} [Fintype V] [Finite E]
    (M : EdgeIndexedMultigraph V E) : Even (oddDegreeVertices M).card := by
  classical
  exact (Finset.even_sum_iff_even_card_odd M.degree).mp M.even_sum_degree

/-- A multiset of edges is a `T`-join when its odd-degree vertices are exactly `T`. -/
def IsTJoin {V E : Type*} [Fintype V] [DecidableEq E]
    (M : EdgeIndexedMultigraph V E) (T : Finset V) (J : Multiset E) : Prop :=
  oddDegreeVertices (multisetGraph M J) = T

/-- A vertex set is `T`-odd when its intersection with `T` has odd cardinality. -/
def IsTOdd {V : Type*} [DecidableEq V] (T S : Finset V) : Prop :=
  Odd (S ∩ T).card

/-- The real edge-multiplicity vector of a multiset of edges. -/
def multiplicityVector {E : Type*} [DecidableEq E] (J : Multiset E) : E → ℝ :=
  fun e => (J.count e : ℝ)

/-- The `T`-join dominant: nonnegative vectors meeting every `T`-odd cut with weight at least one.
Parallel edge identities contribute separately to the cut sum. -/
noncomputable def dominant {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (M : EdgeIndexedMultigraph V E) (T : Finset V) : Set (E → ℝ) := by
  classical
  exact {y | (∀ e, 0 ≤ y e) ∧ ∀ S, IsTOdd T S →
    1 ≤ ∑ e : E, if M.ends e ∈ cutEdges M.underlying S then y e else 0}

/-- A simple graph viewed as a multigraph indexed by its edges. -/
def simpleGraphAsMultigraph {V : Type*} (H : SimpleGraph V) :
    EdgeIndexedMultigraph V H.edgeSet where
  ends e := e.val
  loopless := by
    intro e v he
    apply H.not_isDiag_of_mem_edgeSet e.property
    rw [he]
    rfl

/-- A parity correction of a spanning tree is a join for the tree's odd-degree vertices. -/
def IsParityCorrection {V E : Type*} [Fintype V] [DecidableEq E]
    (M : EdgeIndexedMultigraph V E) (H : SimpleGraph V) (J : Multiset E) : Prop :=
  H ≤ M.underlying ∧ H.IsTree ∧
    IsTJoin M (oddDegreeVertices (simpleGraphAsMultigraph H)) J

open Classical in
/-- **Every `T`-join lies in the `T`-join dominant.** In a finite loopless undirected graph,
possibly with parallel edges, let `T` have even cardinality and let `J` be a multiset of edges
whose odd-degree vertices are exactly `T`. Every `T`-odd cut contains an odd number of edges
of `J`, counting multiplicity, and the edge-multiplicity vector of `J` belongs to the dominant.
For a spanning tree, `IsParityCorrection` specializes `T` to its odd-degree vertices; their
cardinality is even by `even_card_oddDegreeVertices`. Finiteness ensures that degrees and cut
sums count all edge occurrences.

Jack Edmonds and Ellis L. Johnson, "Matching, Euler Tours and the Chinese Postman",
Mathematical Programming (1973). -/
theorem_wanted tJoin_mem_dominant {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] (M : EdgeIndexedMultigraph V E)
    (T : Finset V) (hT : Even T.card) (J : Multiset E) (hJ : IsTJoin M T J) :
    (∀ S, IsTOdd T S → Odd (J.filter fun e =>
      M.ends e ∈ cutEdges M.underlying S).card) ∧
    multiplicityVector J ∈ dominant M T

end MathlibExt.Combinatorics.Optimization.TJoin
