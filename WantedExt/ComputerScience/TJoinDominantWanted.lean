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
public import MathlibExt.ComputerScience.TJoinDominant

@[expose] public section

namespace MathlibExt.Combinatorics.Optimization.TJoin

open SimpleGraph (EdgeIndexedMultigraph)
open MathlibExt.Combinatorics.Optimization.ConstrainedForest (cutEdges)

/-- The odd-degree vertices form an even set, by the multigraph handshake lemma. -/
theorem even_card_oddDegreeVertices {V E : Type*} [Fintype V] [Finite E]
    (M : EdgeIndexedMultigraph V E) : Even (oddDegreeVertices M).card := by
  classical
  exact (Finset.even_sum_iff_even_card_odd M.degree).mp M.even_sum_degree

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

end MathlibExt.Combinatorics.Optimization.TJoin
