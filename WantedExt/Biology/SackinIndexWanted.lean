/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Sackin index of a rooted tree -/

@[expose] public section

namespace WantedExt.Biology.SackinIndexWanted

/-- Children are adjacent vertices one edge farther from the root. -/
noncomputable def children {n : ℕ} (G : SimpleGraph (Fin n)) (root v : Fin n) :
    Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun w => G.Adj v w ∧ G.dist root w = G.dist root v + 1

/-- A finite rooted tree representative with no unary vertices. Vertex numbers are
storage indices, removed by root-preserving isomorphism in `RootedTree`. -/
structure RootedTreeRep where
  vertexCount : ℕ
  graph : SimpleGraph (Fin vertexCount)
  root : Fin vertexCount
  isTree : graph.IsTree
  noUnary : ∀ v, (children graph root v).card = 0 ∨ 2 ≤ (children graph root v).card

/-- The number of edges on the unique path from the root to a vertex. -/
noncomputable def depth (T : RootedTreeRep) (v : Fin T.vertexCount) : ℕ :=
  T.graph.dist T.root v

/-- Leaves are precisely the vertices without children, including the singleton root. -/
noncomputable def leaves (T : RootedTreeRep) : Finset (Fin T.vertexCount) := by
  classical
  exact Finset.univ.filter fun v => children T.graph T.root v = ∅

/-- Root-preserving isomorphism of representatives, with no leaf labels or child order. -/
def Isomorphic (T U : RootedTreeRep) : Prop :=
  ∃ e : T.graph ≃g U.graph, e T.root = U.root

/-- The equivalence relation identifying root-preserving isomorphic representatives. -/
def rootedTreeSetoid : Setoid RootedTreeRep where
  r := Isomorphic
  iseqv := {
    refl := fun T => ⟨SimpleGraph.Iso.refl, rfl⟩
    symm := by
      rintro T U ⟨e, he⟩
      refine ⟨e.symm, ?_⟩
      rw [← he]
      exact e.symm_apply_apply T.root
    trans := by
      rintro T U V ⟨e, he⟩ ⟨f, hf⟩
      refine ⟨f.comp e, ?_⟩
      change f (e T.root) = V.root
      rw [he, hf]
  }

/-- Finite unlabelled rooted trees with unordered children and no unary vertices,
considered up to root-preserving isomorphism. -/
def RootedTree : Type := Quotient rootedTreeSetoid

/-- The Sackin index of a finite rooted tree is the sum of its leaf depths, where depth
counts edges from the root. Every inner vertex has at least two children; binary trees
are included without restricting to them. The singleton tree has its root as its only
leaf, at depth zero. The index is defined on root-preserving isomorphism classes, so
leaves are unlabelled and children unordered.

Source: M. Fischer, "Extremal values of the Sackin tree balance index", Annals of
Combinatorics 25 (2021), 515–541, Section 2 and Definition 2,
https://doi.org/10.1007/s00026-021-00539-2 (also arXiv:1801.10418v6). -/
public def_wanted sackinIndex :
    {S : RootedTree → ℕ // ∀ T : RootedTreeRep,
      S (Quotient.mk rootedTreeSetoid T) = ∑ x ∈ leaves T, depth T x}

end WantedExt.Biology.SackinIndexWanted
