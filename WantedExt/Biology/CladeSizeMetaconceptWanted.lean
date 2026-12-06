/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.Digraph.FiniteDAG
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Multiset.Sort

/-! # Clade size metaconcept of rooted tree balance -/

@[expose] public section

open scoped BigOperators

namespace WantedExt.Biology.CladeSizeMetaconceptWanted

noncomputable section

open Classical in
def children {m : ℕ} (G : Digraph (Fin m)) (v : Fin m) : Finset (Fin m) :=
  Finset.univ.filter (G.Adj v)

open Classical in
/-- A finite rooted tree with `n` leaves and no vertex having exactly one child. -/
structure RootedTree (n : ℕ) where
  vertexCount : ℕ
  graph : Digraph (Fin vertexCount)
  root : Fin vertexCount
  isRootedTree : graph.IsRootedTree root
  noUnary : ∀ v, (children graph v).card ≠ 1
  leafCount : graph.leaves.card = n

open Classical in
def internalVertices {n : ℕ} (T : RootedTree n) : Finset (Fin T.vertexCount) :=
  Finset.univ \ T.graph.leaves

open Classical in
/-- The number of actual descendant leaves; reachability includes the vertex itself. -/
def cladeSize {n : ℕ} (T : RootedTree n) (v : Fin T.vertexCount) : ℕ :=
  (T.graph.leaves.filter (Relation.ReflTransGen T.graph.Adj v)).card

def Isomorphic {n : ℕ} (T U : RootedTree n) : Prop :=
  ∃ e : Fin T.vertexCount ≃ Fin U.vertexCount,
    e T.root = U.root ∧ ∀ v w, T.graph.Adj v w ↔ U.graph.Adj (e v) (e w)

/-- Unlabelled, unordered tree shapes, identified by root-preserving graph isomorphisms. -/
def TreeShape (n : ℕ) : Type := Quot (Isomorphic (n := n))

def treeShape {n : ℕ} (T : RootedTree n) : TreeShape n := Quot.mk _ T

def IsBinary {n : ℕ} (T : RootedTree n) : Prop :=
  ∀ v ∈ internalVertices T, (children T.graph v).card = 2

def BinaryTreeShape (n : ℕ) : Type :=
  {q : TreeShape n // ∃ T : RootedTree n, treeShape T = q ∧ IsBinary T}

abbrev RealGeTwo : Type := {x : ℝ // 2 ≤ x}

def TwoPositive (f : RealGeTwo → ℝ) : Prop := ∀ x, 0 < f x

open Classical in
/-- Data and defining identities for the first-order clade size statistic. -/
structure CladeSizeMetaconcept (n : ℕ) where
  cladeSize_ge_two : ∀ (T : RootedTree n) (v : Fin T.vertexCount),
    v ∈ internalVertices T → 2 ≤ (cladeSize T v : ℝ)
  sequence : TreeShape n → List RealGeTwo
  sequence_sorted : ∀ q, (sequence q).Pairwise (· ≤ ·)
  sequence_multiset : ∀ T : RootedTree n,
    (sequence (treeShape T) : Multiset RealGeTwo) =
      (internalVertices T).attach.val.map
        (fun v => ⟨(cladeSize T v : ℝ), cladeSize_ge_two T v v.property⟩)
  statistic : (RealGeTwo → ℝ) → TreeShape n → ℝ
  statistic_internal : ∀ (f : RealGeTwo → ℝ) (T : RootedTree n),
    statistic f (treeShape T) =
      ∑ v ∈ (internalVertices T).attach,
        f ⟨(cladeSize T v : ℝ), cladeSize_ge_two T v v.property⟩
  statistic_sequence : ∀ (f : RealGeTwo → ℝ) (q : TreeShape n),
    statistic f q = ((sequence q).map f).sum
  singleton : n = 1 → ∀ T : RootedTree n,
    T.vertexCount = 1 ∧ internalVertices T = ∅ ∧
      sequence (treeShape T) = [] ∧ ∀ f : RealGeTwo → ℝ, statistic f (treeShape T) = 0

def binaryStatistic {n : ℕ} (C : CladeSizeMetaconcept n) (f : RealGeTwo → ℝ)
    (T : BinaryTreeShape n) : ℝ := C.statistic f T.val

/-- For each positive leaf count, the clade size sequence lists all internal-vertex
descendant-leaf counts in ascending order, preserving multiplicities. For arbitrary
`f : RealGeTwo → ℝ`, its first-order metaconcept is a statistic on isomorphism classes,
equal both to the internal-vertex sum and to the sum over this sequence. Its binary version
is `binaryStatistic`. At one leaf the tree has one vertex and both sums are empty and zero.
Finiteness is explicit in the vertex type `Fin vertexCount`. Two-positivity is the separate
property `TwoPositive`; order properties use the subtype order on `RealGeTwo`, and convexity
and concavity are understood on the real interval `[2, ∞)`.

Source: M. Fischer, T. N. Hamann, K. Wicke, "Metaconcepts of rooted tree balance",
Bulletin of Mathematical Biology 87(9) (2025), 134, Section 2.1 (pp. 3–4), clade size sequence
(p. 7), order-one metaconcept with `c = 2` (p. 8), and 2-positive functions (p. 9),
https://doi.org/10.1007/s11538-025-01509-y. -/
public def_wanted cladeSizeMetaconcept (n : ℕ) (hn : 1 ≤ n) : CladeSizeMetaconcept n

end
end WantedExt.Biology.CladeSizeMetaconceptWanted
