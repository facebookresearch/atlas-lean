/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Digraph.FiniteDAG
public import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Chain

/-!
# Rooted binary networks with an ancestral root edge

The enumeration uses simple digraphs with a unary root. This is a different
presentation convention from `TreeOfBlobs.RootedBinaryNetwork`, which has a
binary root and allows parallel edges. The underlying directed paths and
acyclicity use the existing `Digraph` definitions.

Source: M. Fuchs and M. Steel, *A dichotomy law for certain classes of phylogenetic networks*,
<https://doi.org/10.1007/s11538-025-01536-9>, §§1.1–1.3;
<https://arxiv.org/abs/2506.23223v3>.
-/

@[expose] public section

namespace Domains.Biology.Phylogenetics.ClosedNetworkClasses

/-- A finite directed graph with a designated root and vertex–leaf-label pairs.

Derived here: this finite representation also accommodates intermediate graphs
while performing a restriction.

Source: Fuchs and Steel, <https://arxiv.org/abs/2506.23223v3>, §§1.1–1.2. -/
structure GraphData where
  vertices : Finset ℕ
  arcs : Finset (ℕ × ℕ)
  root : ℕ
  labels : Finset (ℕ × ℕ)

/-- The simple digraph of the presentation.

Source: Fuchs and Steel, <https://arxiv.org/abs/2506.23223v3>, §1.1. -/
def GraphData.digraph (g : GraphData) : Digraph ℕ where
  Adj a b := (a, b) ∈ g.arcs

/-- Number of edges entering a vertex.

Source: Fuchs and Steel, <https://arxiv.org/abs/2506.23223v3>, §1.1. -/
def GraphData.indegree (g : GraphData) (v : ℕ) : ℕ :=
  (g.arcs.filter fun e => e.2 = v).card

/-- Number of edges leaving a vertex.

Source: Fuchs and Steel, <https://arxiv.org/abs/2506.23223v3>, §1.1. -/
def GraphData.outdegree (g : GraphData) (v : ℕ) : ℕ :=
  (g.arcs.filter fun e => e.1 = v).card

/-- The finite set of positive integers used as leaf labels in a binary presentation.

Source: Fuchs and Steel, <https://arxiv.org/abs/2506.23223v3>, §§1.1–1.2. -/
def GraphData.leafSet (g : GraphData) : Finset ℕ := g.labels.image Prod.snd

/-- A simple, rooted, binary phylogenetic network. The root has degree `(0,1)`;
leaves, tree vertices and reticulations have respective degree pairs `(1,0)`,
`(1,2)` and `(2,1)`. The leaves are bijectively labelled by positive integers
and all vertices are reachable from the root.

Source: Fuchs and Steel, <https://arxiv.org/abs/2506.23223v3>, §1.1. -/
structure GraphData.IsBinary (g : GraphData) : Prop where
  root_mem : g.root ∈ g.vertices
  edge_vertices : ∀ e ∈ g.arcs, e.1 ∈ g.vertices ∧ e.2 ∈ g.vertices
  acyclic : g.digraph.IsAcyclic
  reachable : ∀ v ∈ g.vertices, Relation.ReflTransGen g.digraph.Adj g.root v
  root_degree : g.indegree g.root = 0 ∧ g.outdegree g.root = 1
  degree_cases : ∀ v ∈ g.vertices, v ≠ g.root →
    (g.indegree v = 1 ∧ g.outdegree v = 0) ∨
    (g.indegree v = 1 ∧ g.outdegree v = 2) ∨
    (g.indegree v = 2 ∧ g.outdegree v = 1)
  label_leaf : ∀ e ∈ g.labels, e.1 ∈ g.vertices ∧ g.outdegree e.1 = 0 ∧ 0 < e.2
  label_unique : ∀ v ∈ g.vertices, g.outdegree v = 0 → ∃! i, (v, i) ∈ g.labels
  label_injective : ∀ {v w i}, (v, i) ∈ g.labels → (w, i) ∈ g.labels → v = w

/-- A binary network presentation with auxiliary vertex names.

Derived here: the subtype records validity separately from raw graph data.

Source: Fuchs and Steel, <https://arxiv.org/abs/2506.23223v3>, §1.1. -/
abbrev Presentation := {g : GraphData // g.IsBinary}

/-- A rooted directed graph isomorphism between the vertices of two presentations.
This forgets the leaf labels; they are treated separately when counting networks.

Source: Fuchs and Steel, <https://arxiv.org/abs/2506.23223v3>, §§1.1–1.2. -/
structure ShapeIso (a b : Presentation) where
  verts : {v // v ∈ a.val.vertices} ≃ {v // v ∈ b.val.vertices}
  root_eq : (verts ⟨a.val.root, a.property.root_mem⟩).val = b.val.root
  arc_iff : ∀ u v, ((verts u).val, (verts v).val) ∈ b.val.arcs ↔
    (u.val, v.val) ∈ a.val.arcs

/-- The isomorphisms used for counting must fix every leaf label, while auxiliary
vertex names may change.

Source: Fuchs and Steel, <https://arxiv.org/abs/2506.23223v3>, §1.1. -/
def LabelIso (a b : Presentation) : Prop :=
  ∃ e : ShapeIso a b, ∀ v i, ((e.verts v).val, i) ∈ b.val.labels ↔ (v.val, i) ∈ a.val.labels

/-- Label-preserving directed isomorphism is an equivalence relation.

Source: Fuchs and Steel, <https://arxiv.org/abs/2506.23223v3>, §1.1. -/
theorem labelIso_equivalence : Equivalence LabelIso := by
  refine ⟨?_, ?_, ?_⟩
  · intro a
    exact ⟨⟨Equiv.refl _, rfl, fun _ _ => Iff.rfl⟩, fun _ _ => Iff.rfl⟩
  · rintro a b ⟨e, he⟩
    have hroot : e.verts ⟨a.val.root, a.property.root_mem⟩ =
        ⟨b.val.root, b.property.root_mem⟩ := Subtype.ext e.root_eq
    refine ⟨⟨e.verts.symm, ?_, ?_⟩, ?_⟩
    · rw [← hroot, Equiv.symm_apply_apply]
    · intro u v
      simpa using (e.arc_iff (e.verts.symm u) (e.verts.symm v)).symm
    · intro v i
      simpa using (he (e.verts.symm v) i).symm
  · rintro a b c ⟨e, he⟩ ⟨f, hf⟩
    have hroot : e.verts ⟨a.val.root, a.property.root_mem⟩ =
        ⟨b.val.root, b.property.root_mem⟩ := Subtype.ext e.root_eq
    refine ⟨⟨e.verts.trans f.verts, ?_, ?_⟩, ?_⟩
    · rw [Equiv.trans_apply, hroot, f.root_eq]
    · intro u v
      exact (f.arc_iff (e.verts u) (e.verts v)).trans (e.arc_iff u v)
    · intro v i
      exact (hf (e.verts v) i).trans (he v i)

/-- Rooted binary phylogenetic networks, counted up to a label-preserving directed
isomorphism.

Source: Fuchs and Steel, <https://arxiv.org/abs/2506.23223v3>, §1.1. -/
def Network := Quotient (⟨LabelIso, labelIso_equivalence⟩ : Setoid Presentation)

/-- Pass from auxiliary vertex names to the label-preserving isomorphism class.

Source: Fuchs and Steel, <https://arxiv.org/abs/2506.23223v3>, §1.1. -/
def Presentation.network (a : Presentation) : Network := Quotient.mk _ a

/-- Label-preserving isomorphism preserves the set of leaf labels.

Source: Fuchs and Steel, <https://arxiv.org/abs/2506.23223v3>, §1.1. -/
theorem leafSet_eq_of_labelIso {a b : Presentation} (h : LabelIso a b) :
    a.val.leafSet = b.val.leafSet := by
  obtain ⟨e, he⟩ := h
  ext i
  simp only [GraphData.leafSet, Finset.mem_image, Prod.exists, exists_eq_right]
  constructor
  · rintro ⟨v, hv⟩
    exact ⟨(e.verts ⟨v, (a.property.label_leaf _ hv).1⟩).val, (he _ _).2 hv⟩
  · rintro ⟨v, hv⟩
    let w := e.verts.symm ⟨v, (b.property.label_leaf _ hv).1⟩
    refine ⟨w.val, (he w i).1 ?_⟩
    simpa [w] using hv

/-- Leaf labels of an isomorphism class; auxiliary vertex names do not affect this set.

Source: Fuchs and Steel, <https://arxiv.org/abs/2506.23223v3>, §§1.1–1.2. -/
def Network.leafSet (N : Network) : Finset ℕ :=
  Quotient.lift (fun a : Presentation => a.val.leafSet) (fun _ _ h => leafSet_eq_of_labelIso h) N

/-- Vertex count of an isomorphism class.

Source: Fuchs and Steel, <https://arxiv.org/abs/2506.23223v3>, §1.2, property (P2). -/
def Network.vertexCount (N : Network) : ℕ :=
  Quotient.lift (fun a : Presentation => a.val.vertices.card) (fun a b h => by
    change LabelIso a b at h
    obtain ⟨e, _⟩ := h
    simpa only [Fintype.card_coe] using Fintype.card_congr e.verts) N

/-- Two networks differ only in the names assigned to their leaves if their directed
rooted graphs are isomorphic after forgetting labels.

Source: Fuchs and Steel, <https://arxiv.org/abs/2506.23223v3>, §1.2, property (P1). -/
def IsRelabeling (N M : Network) : Prop :=
  ∃ a b : Presentation, a.network = N ∧ b.network = M ∧ Nonempty (ShapeIso a b)

/-- Keep a vertex if it is on a path from the ancestral root to a selected leaf.

Source: Fuchs and Steel, <https://arxiv.org/abs/2506.23223v3>, §1.2. -/
def OnSelectedPath (g : GraphData) (Y : Finset ℕ) (v : ℕ) : Prop :=
  Relation.ReflTransGen g.digraph.Adj g.root v ∧
    ∃ w i, (w, i) ∈ g.labels ∧ i ∈ Y ∧ Relation.ReflTransGen g.digraph.Adj v w

/-- The root-to-selected-leaves subgraph before suppressing subdivisions. An arc is
kept precisely when its tail is reachable from the root and its head reaches a
selected leaf.

Source: Fuchs and Steel, <https://arxiv.org/abs/2506.23223v3>, §1.2. -/
noncomputable def prune (g : GraphData) (Y : Finset ℕ) : GraphData := by
  classical
  exact { vertices := g.vertices.filter (OnSelectedPath g Y)
          arcs := g.arcs.filter fun e =>
            Relation.ReflTransGen g.digraph.Adj g.root e.1 ∧
              ∃ w i, (w, i) ∈ g.labels ∧ i ∈ Y ∧ Relation.ReflTransGen g.digraph.Adj e.2 w
          root := g.root
          labels := g.labels.filter fun e => e.2 ∈ Y }

/-- Suppress a single in-degree-one, out-degree-one vertex, joining its unique
parent to its unique child. An identical existing arc is merged automatically
because the edge set is a finset.

Source: Fuchs and Steel, <https://arxiv.org/abs/2506.23223v3>, §1.2 and Fig. 3. -/
def Suppresses (g h : GraphData) : Prop :=
  ∃ u v w, v ∈ g.vertices ∧ g.indegree v = 1 ∧ g.outdegree v = 1 ∧
    (u, v) ∈ g.arcs ∧ (v, w) ∈ g.arcs ∧
    h = { g with
      vertices := g.vertices.erase v
      arcs := insert (u, w) ((g.arcs.erase (u, v)).erase (v, w)) }

/-- Restriction to a nonempty subset `Y` of leaf labels. Start with the union of the
root-to-`Y` paths, suppress subdivision vertices and double arcs, and take the
resulting binary network up to label-preserving isomorphism.

Derived here: the empty set has no rooted binary network with an ancestral edge,
so it is not a permissible target. A reflexive-transitive closure records the
finite sequence of suppressions, including no steps when none are needed.

Source: Fuchs and Steel, <https://arxiv.org/abs/2506.23223v3>, §§1.2–1.3 and Fig. 3. -/
def IsRestriction (N : Network) (Y : Finset ℕ) (M : Network) : Prop :=
  Y.Nonempty ∧ Y ⊆ N.leafSet ∧
    ∃ a b : Presentation, a.network = N ∧ b.network = M ∧ b.val.leafSet = Y ∧
      Relation.ReflTransGen Suppresses (prune a.val Y) b.val

end Domains.Biology.Phylogenetics.ClosedNetworkClasses
