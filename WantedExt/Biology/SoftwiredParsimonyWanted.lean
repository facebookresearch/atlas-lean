/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Bioinformatics.Phylogenetics.Parsimony
public import MathlibExt.Combinatorics.Digraph.FiniteDAG
public import Mathlib.InformationTheory.Hamming
public import Mathlib.Basic.NNReal.Defs
public import Mathlib.Tactic.DeriveFintype

/-! # Softwired parsimony of leaf-labelled phylogenetic networks -/

@[expose] public section

namespace WantedExt.Biology.SoftwiredParsimonyWanted

open scoped NNReal
open Cslib.Bioinformatics.Phylogenetics

noncomputable section

/-- Vertex identifiers survive pruning; only `vertices` are present in the graph. -/
structure Topology (n : ℕ) where
  vertices : Finset (Fin n)
  graph : Digraph (Fin n)
  root : Fin n
  deriving Fintype

open Classical in
/-- The children of a vertex. -/
def children {n : ℕ} (T : Topology n) (v : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (T.graph.Adj v)

/-- Restriction to the vertices still present. -/
def activeGraph {n : ℕ} (T : Topology n) : Digraph T.vertices where
  Adj u v := T.graph.Adj u v

open Classical in
/-- A finite rooted DAG, with no arcs incident to absent vertices. -/
def Rooted {n : ℕ} (T : Topology n) : Prop :=
  T.root ∈ T.vertices ∧ T.graph.IsAcyclic ∧
    (∀ u v, T.graph.Adj u v → u ∈ T.vertices ∧ v ∈ T.vertices) ∧
    T.graph.parentsOf T.root = ∅ ∧
    ∀ v ∈ T.vertices, Relation.ReflTransGen T.graph.Adj T.root v

/-- The taxon map is a bijection onto the sinks of the present graph. -/
def LeafLabelled {n : ℕ} {X : Type*} (T : Topology n) (ℓ : X ↪ Fin n) : Prop :=
  (∀ x, ℓ x ∈ T.vertices) ∧
    ∀ v ∈ T.vertices, children T v = ∅ ↔ v ∈ Set.range ℓ

open Classical in
/-- A reduced topology has neither a unary root nor a vertex with one parent and one child. -/
def Reduced {n : ℕ} (T : Topology n) : Prop :=
  (children T T.root).card ≠ 1 ∧
    ∀ v ∈ T.vertices, v ≠ T.root →
      (T.graph.parentsOf v).card = 1 → (children T v).card ≠ 1

open Classical in
/-- A finite rooted phylogenetic network; neither indegrees nor branching are bounded by two.
Labelled leaves may be reticulations. The reduced-topology convention supports the tree-case
identity and includes the one-taxon, one-vertex tree. -/
structure Network (n : ℕ) (X : Type*) where
  topology : Topology n
  label : X ↪ Fin n
  rooted : Rooted topology
  labelled : LeafLabelled topology label
  reduced : Reduced topology

/-- Tree topology, on the present vertices, using the repository's arborescence predicate. -/
def IsTree {n : ℕ} (T : Topology n) : Prop :=
  ∃ h : T.root ∈ T.vertices, (activeGraph T).IsRootedTree ⟨T.root, h⟩

open Classical in
/-- Reticulations are precisely the vertices with more than one parent. -/
def reticulations {n : ℕ} (T : Topology n) : Finset (Fin n) :=
  T.vertices.filter fun v => 1 < (T.graph.parentsOf v).card

open Classical in
/-- One parent choice at each reticulation; different choices may display the same tree. -/
def Switching {n : ℕ} (T : Topology n) : Type :=
  (v : ↑(reticulations T)) → ↑(T.graph.parentsOf v.val)

open Classical in
instance {n : ℕ} (T : Topology n) : Fintype (Switching T) :=
  inferInstanceAs (Fintype ((v : ↑(reticulations T)) → ↑(T.graph.parentsOf v.val)))

/-- Retain the chosen incoming arc at each reticulation and every other arc. -/
def switched {n : ℕ} (T : Topology n) (s : Switching T) : Topology n where
  vertices := T.vertices
  root := T.root
  graph.Adj u v := T.graph.Adj u v ∧
    ∀ h : v ∈ reticulations T, (s ⟨v, h⟩).val = u

/-- Deletion of one unlabelled sink, including all arcs incident to it. -/
def DeleteSink {n : ℕ} {X : Type*} (ℓ : X ↪ Fin n)
    (T U : Topology n) : Prop :=
  ∃ v ∈ T.vertices, v ∉ Set.range ℓ ∧ children T v = ∅ ∧
    U.vertices = T.vertices.erase v ∧ U.root = T.root ∧
    ∀ a b, U.graph.Adj a b ↔ T.graph.Adj a b ∧ a ≠ v ∧ b ≠ v

open Classical in
/-- Suppression of one unlabelled unary vertex, or of an unlabelled unary root. -/
def Suppress {n : ℕ} {X : Type*} (ℓ : X ↪ Fin n)
    (T U : Topology n) : Prop :=
  ∃ v ∈ T.vertices, v ∉ Set.range ℓ ∧ U.vertices = T.vertices.erase v ∧
    ((v = T.root ∧ ∃ w, children T v = {w} ∧ U.root = w ∧
      ∀ a b, U.graph.Adj a b ↔ T.graph.Adj a b ∧ a ≠ v ∧ b ≠ v) ∨
     (v ≠ T.root ∧ ∃ u w, T.graph.parentsOf v = {u} ∧ children T v = {w} ∧
      U.root = T.root ∧ ∀ a b, U.graph.Adj a b ↔
        (T.graph.Adj a b ∧ a ≠ v ∧ b ≠ v) ∨ (a = u ∧ b = w)))

/-- First delete unlabelled sinks to exhaustion, then suppress unary vertices to exhaustion. -/
def Displays {n : ℕ} {X : Type*} (N : Network n X)
    (s : Switching N.topology) (T : Topology n) : Prop :=
  ∃ P : Topology n,
    Relation.ReflTransGen (DeleteSink N.label) (switched N.topology s) P ∧
    (∀ v ∈ P.vertices, children P v = ∅ → v ∈ Set.range N.label) ∧
    Relation.ReflTransGen (Suppress N.label) P T ∧ Reduced T

/-- The trees displayed by at least one switching. -/
def Displayed {n : ℕ} {X : Type*} (N : Network n X) (T : Topology n) : Prop :=
  ∃ s, Displays N s T

/-- The substitution sum for equal-length sequences. -/
def sequenceDistance {S : Type*} (W : S → S → ℝ≥0) {k : ℕ}
    (x y : Fin k → S) : ℝ≥0 := ∑ i, W (x i) (y i)

/-- Parsimony of sequences assigned to all vertices of a tree. -/
def sequenceCost {n k : ℕ} {S : Type*} (W : S → S → ℝ≥0)
    (T : Topology n) (a : Fin n → Fin k → S) : ℝ≥0 :=
  ∑ u ∈ T.vertices, ∑ v ∈ children T u, sequenceDistance W (a u) (a v)

/-- Edge substitution sum for a single site. -/
def siteCost {n : ℕ} {S : Type*} (W : S → S → ℝ≥0)
    (T : Topology n) (a : Fin n → S) : ℝ≥0 :=
  ∑ u ∈ T.vertices, ∑ v ∈ children T u, W (a u) (a v)

/-- Observed states agree at every labelled leaf; the root state is unrestricted. -/
def Extends {n : ℕ} {X S : Type*} (ℓ : X ↪ Fin n)
    (s : X → S) (a : Fin n → S) : Prop := ∀ x, a (ℓ x) = s x

open Classical in
/-- Root-conditional subtree cost. The top value represents an impossible assignment. -/
def conditionalCost {n : ℕ} {X S : Type*} [Fintype S]
    (W : S → S → ℝ≥0) (T : Topology n) (ℓ : X ↪ Fin n)
    (s : X → S) (v : Fin n) (b : S) : WithTop ℝ≥0 :=
  let D := T.vertices.filter (Relation.ReflTransGen T.graph.Adj v)
  (Finset.univ.filter fun a : Fin n → S => a v = b ∧
    ∀ x, ℓ x ∈ D → a (ℓ x) = s x).inf fun a =>
      ∑ u ∈ D, ∑ w ∈ children T u, (W (a u) (a w) : WithTop ℝ≥0)

/-- The supplied binary tree represents this topology with natural-valued substitution costs. -/
def Represents {n : ℕ} {X S : Type*} (c : S → S → ℕ)
    (T : Topology n) (ℓ : X ↪ Fin n) (v : Fin n) :
    FelsensteinPruning.Tree X S Parsimony.Cost → Prop
  | .leaf x => v = ℓ x ∧ children T v = ∅
  | .node P l Q r =>
    P = (fun a b => MinTropical.trop (c a b : WithTop ℕ)) ∧
    Q = (fun a b => MinTropical.trop (c a b : WithTop ℕ)) ∧
    ∃ u w, u ≠ w ∧ children T v = {u, w} ∧
      Represents c T ℓ u l ∧ Represents c T ℓ w r

/-- Nonempty, disjoint blocks covering all alignment sites. -/
def BlockPartition {k : ℕ} (B : Finset (Finset (Fin k))) : Prop :=
  (∀ b ∈ B, b.Nonempty) ∧ (B : Set (Finset (Fin k))).Pairwise Disjoint ∧ B.biUnion id = Finset.univ

/-- Independent site choices of displayed trees and leaf-consistent vertex assignments. -/
def networkCosts {n k : ℕ} {X S : Type*} (W : S → S → ℝ≥0)
    (N : Network n X) (A : Fin k → X → S) : Set ℝ≥0 :=
  {z | ∃ T : Fin k → Topology n, ∃ a : Fin k → Fin n → S,
    (∀ i, Displayed N (T i) ∧ Extends N.label (A i) (a i)) ∧
      z = ∑ i, siteCost W (T i) (a i)}

/-- Block choices share a displayed tree within each block; vertex states remain site-specific. -/
def blockCosts {n k : ℕ} {X S : Type*} (W : S → S → ℝ≥0)
    (N : Network n X) (A : Fin k → X → S) (B : Finset (Finset (Fin k))) : Set ℝ≥0 :=
  {z | ∃ T : ↑B → Topology n, ∃ a : Fin k → Fin n → S,
    (∀ b, Displayed N (T b) ∧ ∀ i ∈ b.val, Extends N.label (A i) (a i)) ∧
      z = ∑ b : ↑B, ∑ i ∈ b.val, siteCost W (T b) (a i)}

/-- The score functions and the set of minimizing networks; their values are specified below. -/
structure Scores (X S : Type*) where
  tree : {n : ℕ} → Topology n → (X ↪ Fin n) → (X → S) → ℝ≥0
  network : {n k : ℕ} → Network n X → (Fin k → X → S) → ℝ≥0
  block : {n k : ℕ} → Network n X → (Fin k → X → S) → Finset (Finset (Fin k)) → ℝ≥0
  optimal : {k : ℕ} → ℕ → (Fin k → X → S) → Set ((n : ℕ) × Network n X)

open Classical in
/-- Softwired parsimony for finite nonempty state alphabets and nonnegative real substitution
costs with zero diagonal. Tree site costs are attained minima over leaf-consistent assignments,
including the root. Sankoff's subtree recursion applies to arbitrary branching; the natural-cost
binary specialization uses the existing `sankoff` and `exists_edgeCost_eq_sankoff` declarations.
No symmetry or triangle inequality is assumed, and costs are evaluated on the suppressed tree.

Labelled leaves may themselves be reticulations, with multiple incoming arcs.
A switching keeps one incoming arc per reticulation. Its displayed tree is obtained by repeated
unlabelled-sink deletion followed by unary-vertex and unary-root suppression. Displayed trees
retain exactly the taxon leaves. Switching counts are products of indegrees, or `2^r` for binary
reticulations; distinct switchings need not give distinct displayed trees.

For an alignment, the network score is the sum of the minimum tree cost at each site, so sites
may choose different trees. Fixed-reticulation optimization minimizes this score. For a tree
network the displayed family is a singleton and the score is ordinary parsimony. `Reduced`
is the topology convention supporting this literal identity: the input tree has no unary root
or internal vertex to suppress. Nonoverlapping blocks instead minimize the sum of their site
costs on one shared displayed tree per block.

Source: C. Than, D. Ruths and L. Nakhleh, "PhyloNet: a software package for analyzing and
reconstructing reticulate evolutionary relationships", BMC Bioinformatics 9 (2008), 322,
Definitions 1–3, https://doi.org/10.1186/1471-2105-9-322. Nonempty alphabets and reduced finite
rooted topologies are the standard phylogenetic background conventions. -/
public def_wanted softwiredParsimony (X S : Type*) [Fintype S] [DecidableEq S] [Nonempty S]
    (W : S → S → ℝ≥0) (hW : ∀ a, W a a = 0) :
    {C : Scores X S //
      (∀ k (x y : Fin k → S),
        sequenceDistance (fun a b => if a = b then 0 else 1) x y =
          (hammingDist x y : ℝ≥0)) ∧
      (∀ n k (T : Topology n) (a : Fin n → Fin k → S),
        sequenceCost W T a = ∑ i, siteCost W T (fun v => a v i)) ∧
      (∀ n (T : Topology n) (ℓ : X ↪ Fin n), Rooted T → IsTree T → LeafLabelled T ℓ →
        ∀ s, IsLeast {z | ∃ a, Extends ℓ s a ∧ z = siteCost W T a} (C.tree T ℓ s)) ∧
      (∀ n (T : Topology n) (ℓ : X ↪ Fin n), Rooted T → IsTree T → LeafLabelled T ℓ →
        ∀ s v, v ∈ T.vertices → ∀ a,
          conditionalCost W T ℓ s v a =
            (if ∃ x, ℓ x = v ∧ s x ≠ a then ⊤ else 0) +
              ∑ w ∈ children T v, Finset.univ.inf (fun b =>
                (W a b : WithTop ℝ≥0) + conditionalCost W T ℓ s w b)) ∧
      (∀ n (T : Topology n) (ℓ : X ↪ Fin n), Rooted T → IsTree T → LeafLabelled T ℓ →
        ∀ s, (C.tree T ℓ s : WithTop ℝ≥0) =
          Finset.univ.inf (conditionalCost W T ℓ s T.root)) ∧
      (∀ n (T : Topology n) (ℓ : X ↪ Fin n), Rooted T → IsTree T → LeafLabelled T ℓ →
        ∀ (c : S → S → ℕ), (∀ a b, W a b = (c a b : ℝ≥0)) →
        ∀ (t : FelsensteinPruning.Tree X S Parsimony.Cost), Represents c T ℓ T.root t →
        ∀ s, ∃ (a : S) (h : Parsimony.sankoff s t a ≠ ⊤),
          (∀ b, Parsimony.sankoff s t a ≤ Parsimony.sankoff s t b) ∧
          C.tree T ℓ s =
            (((Parsimony.edgeCost t a (Classical.choose
              (Parsimony.exists_edgeCost_eq_sankoff s t a h))).untopD (0 : ℕ) : ℕ) : ℝ≥0)) ∧
      (∀ n (N : Network n X) (s : Switching N.topology) v,
        v ∈ reticulations N.topology →
          ((switched N.topology s).graph.parentsOf v).card = 1) ∧
      (∀ n (N : Network n X),
        Fintype.card (Switching N.topology) =
          ∏ v ∈ reticulations N.topology, (N.topology.graph.parentsOf v).card) ∧
      (∀ n (N : Network n X),
        (∀ v ∈ reticulations N.topology, (N.topology.graph.parentsOf v).card = 2) →
        Fintype.card (Switching N.topology) = 2 ^ (reticulations N.topology).card) ∧
      (∀ n (N : Network n X), (∀ s, ∃ T, Displays N s T) ∧
        {T | Displayed N T}.Finite ∧ {T | Displayed N T}.Nonempty ∧
        ∀ T, Displayed N T → Rooted T ∧ IsTree T ∧ LeafLabelled T N.label) ∧
      (∀ n k (N : Network n X) (A : Fin k → X → S),
        IsLeast (networkCosts W N A) (C.network N A) ∧
        ∃ m : Fin k → ℝ≥0,
          (∀ i, IsLeast {z | ∃ T, Displayed N T ∧ z = C.tree T N.label (A i)} (m i)) ∧
          C.network N A = ∑ i, m i) ∧
      (∀ n k (N : Network n X) (A : Fin k → X → S), IsTree N.topology →
        (∀ T, Displayed N T ↔ T = N.topology) ∧
        C.network N A = ∑ i, C.tree N.topology N.label (A i)) ∧
      (∀ k r (A : Fin k → X → S) n (N : Network n X),
        ⟨n, N⟩ ∈ C.optimal r A ↔ (reticulations N.topology).card = r ∧
          ∀ m (M : Network m X), (reticulations M.topology).card = r →
            C.network N A ≤ C.network M A) ∧
      (∀ n k (N : Network n X) (A : Fin k → X → S) (B : Finset (Finset (Fin k))),
        BlockPartition B → IsLeast (blockCosts W N A B) (C.block N A B) ∧
          ∃ m : ↑B → ℝ≥0,
            (∀ b, IsLeast {z | ∃ T, Displayed N T ∧
              z = ∑ i ∈ b.val, C.tree T N.label (A i)} (m b)) ∧
            C.block N A B = ∑ b : ↑B, m b)}

end

end WantedExt.Biology.SoftwiredParsimonyWanted
