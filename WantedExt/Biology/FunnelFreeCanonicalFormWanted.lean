/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.Digraph.FiniteDAG
public import Mathlib.Combinatorics.Quiver.Path.Weight
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Operations

/-! # Funnel-free canonical forms of phylogenetic networks -/

@[expose] public section

namespace WantedExt.Biology.FunnelFreeCanonicalFormWanted

/-- A finite rooted acyclic directed multigraph with taxon-labelled leaves and nonempty
sets of positive real edge lengths. Parallel edges are retained during reduction.
Finite carriers are indexed by `Fin`; their indices are forgotten by isomorphism. -/
structure WeightedDAG (X : Type*) where
  vertexCount : ℕ
  edgeCount : ℕ
  source : Fin edgeCount → Fin vertexCount
  target : Fin edgeCount → Fin vertexCount
  root : Fin vertexCount
  leaf : X ↪ Fin vertexCount
  leaves : ∀ v, v ∈ Set.range leaf ↔ ∀ e, source e ≠ v
  lengths : Fin edgeCount → Set ℝ
  lengths_nonempty : ∀ e, (lengths e).Nonempty
  lengths_positive : ∀ e l, l ∈ lengths e → 0 < l
  acyclic : (Digraph.mk (fun u v => ∃ e, source e = u ∧ target e = v)).IsAcyclic
  root_source : ∀ e, target e ≠ root
  reachable : ∀ v,
    Relation.ReflTransGen (fun u w => ∃ e, source e = u ∧ target e = w) root v

/-- The underlying digraph forgets the identities of parallel edges. -/
def graph {X : Type*} (N : WeightedDAG X) : Digraph (Fin N.vertexCount) :=
  ⟨fun u v => ∃ e, N.source e = u ∧ N.target e = v⟩

/-- There is at most one edge for each ordered pair of vertices. -/
def NoParallel {X : Type*} (N : WeightedDAG X) : Prop :=
  Function.Injective (fun e => (N.source e, N.target e))

/-- A network is an ordinary rooted DAG; multigraphs occur only as reduction states. -/
abbrev Network (X : Type*) := {N : WeightedDAG X // NoParallel N}

/-- A funnel has at least one incoming edge and exactly one outgoing edge. -/
def IsFunnel {X : Type*} (N : WeightedDAG X) (v : Fin N.vertexCount) : Prop :=
  (∃ e, N.target e = v) ∧ ∃! e, N.source e = v

/-- Canonicality is the absence of funnels, including reticulation funnels. -/
def IsCanonical {X : Type*} (N : WeightedDAG X) : Prop :=
  ∀ v, ¬ IsFunnel N v

/-- An isomorphism preserves incidence, the root, taxon labels and entire length sets. -/
structure Iso {X : Type*} (N M : WeightedDAG X) where
  vertex : Fin N.vertexCount ≃ Fin M.vertexCount
  edge : Fin N.edgeCount ≃ Fin M.edgeCount
  source : ∀ e, vertex (N.source e) = M.source (edge e)
  target : ∀ e, vertex (N.target e) = M.target (edge e)
  root : vertex N.root = M.root
  leaf : ∀ x, vertex (N.leaf x) = M.leaf x
  lengths : ∀ e, N.lengths e = M.lengths (edge e)

/-- Each arrow records an edge and one permitted length on that edge. -/
@[instance_reducible]
def weightedQuiver {X : Type*} (N : WeightedDAG X) : Quiver (Fin N.vertexCount) where
  Hom u v := {p : Fin N.edgeCount × ℝ //
    N.source p.1 = u ∧ N.target p.1 = v ∧ p.2 ∈ N.lengths p.1}

/-- A weighted DAG has the NELP (no equally long paths) property when no two distinct weighted paths
with the same endpoints, each edge taken with one of its lengths, have the same total length (Pardi
and Scornavacca 2015, Definition 2). -/
def NELP {X : Type*} (N : WeightedDAG X) : Prop :=
  letI : Quiver (Fin N.vertexCount) := weightedQuiver N
  ∀ u v : Fin N.vertexCount,
    Function.Injective (Quiver.Path.addWeight
      (fun {a b} (e : (weightedQuiver N).Hom a b) => e.val.2) : Quiver.Path u v → ℝ)

/-- R1 at `v`: delete the funnel, keep every nonincident edge, and replace each incoming
edge by its composition with the unique outgoing edge. New parallel edges remain distinct. -/
def R1At {X : Type*} (N M : WeightedDAG X) (v : Fin N.vertexCount) : Prop :=
  (∃ e, N.target e = v) ∧
  ∃ out : Fin N.edgeCount, N.source out = v ∧
    (∀ e, N.source e = v → e = out) ∧
    ∃ vertex : Fin M.vertexCount ↪ Fin N.vertexCount,
      (∀ u, u ∈ Set.range vertex ↔ u ≠ v) ∧
      vertex M.root = N.root ∧
      (∀ x, vertex (M.leaf x) = N.leaf x) ∧
      ∃ edge : Fin M.edgeCount ≃
          ({e : Fin N.edgeCount // N.source e ≠ v ∧ N.target e ≠ v} ⊕
            {e : Fin N.edgeCount // N.target e = v}),
        ∀ e, match edge e with
        | .inl old =>
          vertex (M.source e) = N.source old.val ∧
          vertex (M.target e) = N.target old.val ∧ M.lengths e = N.lengths old.val
        | .inr incoming =>
          vertex (M.source e) = N.source incoming.val ∧
          vertex (M.target e) = N.target out ∧
          M.lengths e = Set.image2 (fun a b : ℝ => a + b)
            (N.lengths incoming.val) (N.lengths out)

/-- One funnel-suppression step. -/
def R1 {X : Type*} (N M : WeightedDAG X) : Prop :=
  ∃ v, R1At N M v

/-- R2 merges all edges of one parallel class, taking the union of their length sets. -/
def R2 {X : Type*} (N M : WeightedDAG X) : Prop :=
  ∃ u w : Fin N.vertexCount,
    (∃ e f : Fin N.edgeCount, e ≠ f ∧ N.source e = u ∧ N.target e = w ∧
      N.source f = u ∧ N.target f = w) ∧
    ∃ vertex : Fin M.vertexCount ≃ Fin N.vertexCount,
      vertex M.root = N.root ∧
      (∀ x, vertex (M.leaf x) = N.leaf x) ∧
      ∃ edge : Fin M.edgeCount ≃
          ({e : Fin N.edgeCount // ¬ (N.source e = u ∧ N.target e = w)} ⊕ Unit),
        ∀ e, match edge e with
        | .inl old =>
          vertex (M.source e) = N.source old.val ∧
          vertex (M.target e) = N.target old.val ∧ M.lengths e = N.lengths old.val
        | .inr _ =>
          vertex (M.source e) = u ∧ vertex (M.target e) = w ∧
          M.lengths e = ⋃ old : {e : Fin N.edgeCount // N.source e = u ∧ N.target e = w},
            N.lengths old.val

/-- An application of either reduction rule. -/
def Reduction {X : Type*} (N M : WeightedDAG X) : Prop :=
  R1 N M ∨ R2 N M

/-- A weighted tree has no reticulations or parallel edges and one length per edge. -/
def IsTree {X : Type*} (T : WeightedDAG X) : Prop :=
  (graph T).IsRootedTree T.root ∧ NoParallel T ∧
    ∀ e, (T.lengths e).Subsingleton

/-- Containment uses embeddings of vertices and edges, retaining the root and every taxon,
with each tree edge length chosen from the corresponding network edge. -/
def IsContained {X : Type*} (T N : WeightedDAG X) : Prop :=
  ∃ vertex : Fin T.vertexCount ↪ Fin N.vertexCount,
    ∃ edge : Fin T.edgeCount ↪ Fin N.edgeCount,
      vertex T.root = N.root ∧
      (∀ x, vertex (T.leaf x) = N.leaf x) ∧
      ∀ e, vertex (T.source e) = N.source (edge e) ∧
        vertex (T.target e) = N.target (edge e) ∧ T.lengths e ⊆ N.lengths (edge e)

/-- Displayed-tree suppression removes only vertices of indegree and outdegree one. -/
def TreeSuppression {X : Type*} (N M : WeightedDAG X) : Prop :=
  ∃ v, R1At N M v ∧ ∃! e, N.target e = v

/-- A displayed tree is a fully suppressed contained weighted tree, up to isomorphism. -/
def IsDisplayed {X : Type*} (N T : WeightedDAG X) : Prop :=
  IsTree T ∧ IsCanonical T ∧
    ∃ U V : WeightedDAG X, IsTree U ∧ IsContained U N ∧
      Relation.ReflTransGen TreeSuppression U V ∧ IsCanonical V ∧ Nonempty (Iso V T)

/-- Displayed weighted-tree families agree independently of vertex and edge indices. -/
def Indistinguishable {X : Type*} (N M : WeightedDAG X) : Prop :=
  ∀ T : WeightedDAG X, IsDisplayed N T ↔ IsDisplayed M T

/-- A canonical form is a funnel-free network with the same displayed weighted trees. -/
def IsCanonicalForm {X : Type*} (N C : Network X) : Prop :=
  IsCanonical C.val ∧ Indistinguishable N.val C.val

/-- Every finite phylogenetic network has an indistinguishable funnel-free canonical form
obtained by R1 and R2 until neither applies. Every reachable terminal reduction state has
no parallel edges and is a canonical form. If the input has NELP, every such result has
NELP, and its canonical NELP form is unique up to isomorphism.

Two NELP networks are indistinguishable if and only if their canonical NELP forms are
isomorphic. A canonical NELP network is itself the unique canonical NELP network, up to
isomorphism, with its displayed weighted trees, and is therefore reconstructible from them.

The finite rooted-DAG convention is explicit in `WeightedDAG`; edge-length sets need not
be finite. Ordinary networks have no parallel edges, while reduction states retain them
until R2. All finite vertex and edge carriers are represented by `Fin` indices, and
isomorphisms preserve roots, taxon labels, incidence and length sets.

Source: F. Pardi and C. Scornavacca, "Reconstructible phylogenetic networks: do not
distinguish the indistinguishable", PLoS Computational Biology 11 (2015), e1004135,
Theorem 1, Corollaries 1–2 and Methods (R1–R2), https://doi.org/10.1371/journal.pcbi.1004135. -/
public theorem_wanted funnelFreeCanonicalForm (X : Type*) (N : Network X) :
    (∃ C : Network X, IsCanonicalForm N C ∧
      Relation.ReflTransGen Reduction N.val C.val ∧
      (∀ M : WeightedDAG X, ¬ Reduction C.val M) ∧
      (NELP N.val → NELP C.val ∧
        ∀ D : Network X, IsCanonicalForm N D → NELP D.val →
          Nonempty (Iso C.val D.val))) ∧
    (∀ M : WeightedDAG X, Relation.ReflTransGen Reduction N.val M →
      (∀ M' : WeightedDAG X, ¬ Reduction M M') →
      ∃ h : NoParallel M, IsCanonicalForm N ⟨M, h⟩ ∧ (NELP N.val → NELP M)) ∧
    (∀ N₂ C₁ C₂ : Network X, NELP N.val → NELP N₂.val →
      IsCanonicalForm N C₁ → IsCanonicalForm N₂ C₂ → NELP C₁.val → NELP C₂.val →
      (Indistinguishable N.val N₂.val ↔ Nonempty (Iso C₁.val C₂.val))) ∧
    (IsCanonical N.val → NELP N.val →
      ∀ D : Network X, IsCanonical D.val → NELP D.val →
        Indistinguishable N.val D.val → Nonempty (Iso N.val D.val))

end WantedExt.Biology.FunnelFreeCanonicalFormWanted
