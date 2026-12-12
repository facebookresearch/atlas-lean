/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.ClosedNetworkClasses
public import Mathlib.Data.Finset.Interval
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Topology.Order.OrderClosed

/-!
# Closed, tight, and particular classes of binary phylogenetic networks

The ambient slice includes **all subsets** of `[n]`; the semi-simplicial enumeration
instead uses the exact label set `[n]`. Both count up to label-preserving isomorphism.

Source: Fuchs and Steel, <https://arxiv.org/abs/2506.23223v3>, §§1–4.
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace Domains.Biology.Phylogenetics.ClosedNetworkClasses

/-- The class of networks having some representative with the specified property.

Derived here: the isomorphism quotient counts each network once, not once per presentation.

Source: Fuchs and Steel, <https://arxiv.org/abs/2506.23223v3>, §§1.1–1.2. -/
def representedBy (P : Presentation → Prop) : Set Network :=
  {N | ∃ a : Presentation, a.network = N ∧ P a}

/-- A reticulation is a vertex of in-degree two in a binary network.

Source: Fuchs and Steel, <https://arxiv.org/abs/2506.23223v3>, §1.1. -/
def GraphData.IsReticulation (g : GraphData) (v : ℕ) : Prop :=
  v ∈ g.vertices ∧ g.indegree v = 2

/-- The number of reticulation vertices in the presentation.

Source: Fuchs and Steel, <https://arxiv.org/abs/2506.23223v3>, §§1.1 and 4.2. -/
def GraphData.reticulationCount (g : GraphData) : ℕ :=
  (g.vertices.filter fun v => g.indegree v = 2).card

/-- A tree-child network has a child which is a tree vertex or leaf at every non-leaf.
In a binary network a child of in-degree one is exactly such a child.

Source: Fuchs and Steel, <https://arxiv.org/abs/2506.23223v3>, §1.1. -/
def GraphData.IsTreeChild (g : GraphData) : Prop :=
  ∀ v ∈ g.vertices, 0 < g.outdegree v → ∃ w, (v, w) ∈ g.arcs ∧ g.indegree w = 1

/-- A shortcut is an edge whose endpoints are also joined by a directed path after
that edge is deleted.

Source: Fuchs and Steel, <https://arxiv.org/abs/2506.23223v3>, §1.1. -/
def GraphData.HasShortcut (g : GraphData) : Prop :=
  ∃ u v, (u, v) ∈ g.arcs ∧
    Relation.TransGen (fun x y => (x, y) ∈ g.arcs.erase (u, v)) u v

/-- Binary phylogenetic trees have no reticulations.

Source: Fuchs and Steel, <https://arxiv.org/abs/2506.23223v3>, §§1.1 and 2. -/
def trees : Set Network := representedBy fun a => ∀ v, ¬ a.val.IsReticulation v

/-- The class of all binary tree-child networks.

Source: Fuchs and Steel, <https://arxiv.org/abs/2506.23223v3>, §1.1. -/
def treeChild : Set Network := representedBy fun a => a.val.IsTreeChild

/-- Normal networks are tree-child and have no shortcut edges.

Source: Fuchs and Steel, <https://arxiv.org/abs/2506.23223v3>, §1.1. -/
def normal : Set Network := representedBy fun a => a.val.IsTreeChild ∧ ¬ a.val.HasShortcut

/-- The normal class is contained in the tree-child class.

Source: Fuchs and Steel, <https://arxiv.org/abs/2506.23223v3>, §1.1. -/
theorem normal_subset_treeChild : normal ⊆ treeChild := by
  rintro N ⟨a, ha, h, _⟩
  exact ⟨a, ha, h⟩

/-- Networks with at most `k` reticulations.

Source: Fuchs and Steel, <https://arxiv.org/abs/2506.23223v3>, §§1.3 and 4.2. -/
def boundedReticulations (k : ℕ) : Set Network :=
  representedBy fun a => a.val.reticulationCount ≤ k

/-- The class of tree-child networks with at most `k` reticulations.

Source: Fuchs and Steel, <https://arxiv.org/abs/2506.23223v3>, §4.2. -/
def boundedTreeChild (k : ℕ) : Set Network := treeChild ∩ boundedReticulations k

/-- The reticulation-bounded classes increase with the bound.

Derived here by keeping the same representative and weakening its numerical bound.

Source: Fuchs and Steel, <https://arxiv.org/abs/2506.23223v3>, §§1.3 and 4.2. -/
theorem boundedReticulations_mono : Monotone boundedReticulations := by
  intro j k hjk N
  rintro ⟨a, rfl, ha⟩
  exact ⟨a, rfl, ha.trans hjk⟩

/-- Height at most `k`: every root-to-leaf directed path has at most `k` edges.

Source: Fuchs and Steel, <https://arxiv.org/abs/2506.23223v3>, §1.3. -/
def boundedHeight (k : ℕ) : Set Network := representedBy fun a =>
  ∀ p ∈ a.val.digraph.paths, p.head? = some a.val.root →
    (∃ v i, p.getLast? = some v ∧ (v, i) ∈ a.val.labels) → p.length - 1 ≤ k

/-- A gall is the unordered pair of distinct directed paths with common top tree
vertex and common bottom reticulation, and no shared internal vertex.

Source: Fuchs and Steel, <https://arxiv.org/abs/2506.23223v3>, §1.1. -/
def GraphData.IsGall (g : GraphData) (c : Finset (List ℕ)) : Prop :=
  ∃ t b p q, p ≠ q ∧ c = {p, q} ∧ t ∈ g.vertices ∧ g.indegree t = 1 ∧
    g.outdegree t = 2 ∧ g.IsReticulation b ∧ p ∈ g.digraph.paths ∧ q ∈ g.digraph.paths ∧
    p.head? = some t ∧ q.head? = some t ∧ p.getLast? = some b ∧ q.getLast? = some b ∧
    p.toFinset ∩ q.toFinset = {t, b}

/-- The union of the arcs of both branches of a gall.

Derived here: consecutive vertices are paired to represent the set of branch edges.

Source: Fuchs and Steel, <https://arxiv.org/abs/2506.23223v3>, §1.1. -/
def gallArcs (c : Finset (List ℕ)) : Finset (ℕ × ℕ) :=
  c.biUnion fun p => (p.zip p.tail).toFinset

/-- In a galled network each reticulation belongs to exactly one gall.

Source: Fuchs and Steel, <https://arxiv.org/abs/2506.23223v3>, §1.1. -/
def GraphData.IsGalled (g : GraphData) : Prop :=
  ∀ v, g.IsReticulation v → ∃! c, g.IsGall c ∧ ∃ p ∈ c, v ∈ p

/-- The class of galled networks.

Source: Fuchs and Steel, <https://arxiv.org/abs/2506.23223v3>, §§1.1 and 3.2. -/
def galled : Set Network := representedBy fun a => a.val.IsGalled

/-- Galled trees are galled networks with pairwise edge-disjoint galls.

Source: Fuchs and Steel, <https://arxiv.org/abs/2506.23223v3>, §§1.1 and 4.1. -/
def galledTrees : Set Network := representedBy fun a => a.val.IsGalled ∧
  ∀ c d, a.val.IsGall c → a.val.IsGall d → c ≠ d → Disjoint (gallArcs c) (gallArcs d)

/-- Galled trees are galled networks.

Source: Fuchs and Steel, <https://arxiv.org/abs/2506.23223v3>, §1.1. -/
theorem galledTrees_subset_galled : galledTrees ⊆ galled := by
  rintro N ⟨a, ha, h, _⟩
  exact ⟨a, ha, h⟩

/-- A simplicial network has a leaf child below every reticulation.

Source: Fuchs and Steel, <https://arxiv.org/abs/2506.23223v3>, §1.3. -/
def simplicial : Set Network := representedBy fun a =>
  ∀ v, a.val.IsReticulation v → ∃ w, (v, w) ∈ a.val.arcs ∧ a.val.outdegree w = 0

/-- A semi-simplicial network has below each reticulation either a single leaf or a
rooted tree. For the latter no descendant of its child is a reticulation.

Source: Fuchs and Steel, <https://arxiv.org/abs/2506.23223v3>, §1.3 and §7. -/
def semiSimplicial : Set Network := representedBy fun a =>
  ∀ v, a.val.IsReticulation v → ∃ w, (v, w) ∈ a.val.arcs ∧
    ∀ u, Relation.ReflTransGen a.val.digraph.Adj w u → ¬ a.val.IsReticulation u

/-- A tree-based network has a spanning rooted support tree with exactly the original
leaves. The support tree may have subdivided edges.

Source: Fuchs and Steel, <https://arxiv.org/abs/2506.23223v3>, §1.3, referring to [13]. -/
def treeBased : Set Network := representedBy fun a =>
  ∃ E : Finset (ℕ × ℕ), E ⊆ a.val.arcs ∧
    let G : Digraph {v // v ∈ a.val.vertices} := ⟨fun x y => (x.val, y.val) ∈ E⟩
    G.IsRootedTree ⟨a.val.root, a.property.root_mem⟩ ∧
    ∀ v, (∀ w, ¬ G.Adj v w) ↔ a.val.outdegree v.val = 0

/-- Property (P1): relabelling the leaves of a member by distinct positive integers
keeps the result in the class.

Source: Fuchs and Steel, <https://arxiv.org/abs/2506.23223v3>, §1.2. -/
def RelabelClosed (C : Set Network) : Prop := ∀ ⦃N M⦄, N ∈ C → IsRelabeling N M → M ∈ C

/-- Property (P2): the vertex count is bounded by a fixed function of the leaf count.

Source: Fuchs and Steel, <https://arxiv.org/abs/2506.23223v3>, §1.2. -/
def HasVertexBound (C : Set Network) : Prop :=
  ∃ f : ℕ → ℕ, ∀ N ∈ C, N.vertexCount ≤ f N.leafSet.card

/-- Property (P3): restriction to any nonempty subset of leaves keeps a network in
its class. The empty set is excluded because there is no binary network on it.

Source: Fuchs and Steel, <https://arxiv.org/abs/2506.23223v3>, §§1.2–1.3. -/
def RestrictionClosed (C : Set Network) : Prop :=
  ∀ ⦃N Y M⦄, N ∈ C → IsRestriction N Y M → M ∈ C

/-- A closed class satisfies properties (P1), (P2), and (P3).

Source: Fuchs and Steel, <https://arxiv.org/abs/2506.23223v3>, §§1.2–1.3. -/
def IsClosedClass (C : Set Network) : Prop :=
  RelabelClosed C ∧ HasVertexBound C ∧ RestrictionClosed C

/-- The slice `Cₙ` consists of the networks of `C` whose labels are contained in `[n]`.

Source: Fuchs and Steel, <https://arxiv.org/abs/2506.23223v3>, §1.2. -/
def below (C : Set Network) (n : ℕ) : Set Network :=
  {N ∈ C | N.leafSet ⊆ Finset.Icc 1 n}

/-- The size of the slice on exactly the labelled leaf set `[n]`.

Source: Fuchs and Steel, <https://arxiv.org/abs/2506.23223v3>, §1.2 and Theorem 3.3. -/
noncomputable def exactCount (C : Set Network) (n : ℕ) : ℕ :=
  Nat.card {N : Network // N ∈ C ∧ N.leafSet = Finset.Icc 1 n}

/-- The proportion `|C ∩ Nₙ| / |Nₙ|`. The counting statements use finite slices.

Derived here: the value at an empty denominator slice is zero by real division.

Source: Fuchs and Steel, <https://arxiv.org/abs/2506.23223v3>, equation (3). -/
noncomputable def proportion (C N : Set Network) (n : ℕ) : ℝ :=
  (Nat.card (C ∩ below N n : Set Network) : ℝ) / (Nat.card (below N n) : ℝ)

/-- A network class satisfying (P1) and (P2) is tight if every closed subclass is
the whole class or has slice proportions tending to zero.

Source: Fuchs and Steel, <https://arxiv.org/abs/2506.23223v3>, §3.1, equation (3). -/
def IsTight (N : Set Network) : Prop :=
  RelabelClosed N ∧ HasVertexBound N ∧
    ∀ C ⊆ N, IsClosedClass C → C = N ∨ Tendsto (proportion C N) atTop (𝓝 0)

/-- The union of all closed subclasses of the ambient class.

Source: Fuchs and Steel, <https://arxiv.org/abs/2506.23223v3>, §3.1. -/
def closedCore (N : Set Network) : Set Network :=
  {x | ∃ C ⊆ N, IsClosedClass C ∧ x ∈ C}

/-- A closed subclass is contained in the union of all closed subclasses.

Source: Fuchs and Steel, <https://arxiv.org/abs/2506.23223v3>, §3.1. -/
theorem subset_closedCore {C N : Set Network} (h : C ⊆ N) (hc : IsClosedClass C) :
    C ⊆ closedCore N := fun _ hx => ⟨C, h, hc, hx⟩

/-- The closed core is contained in the ambient class and is itself closed if that
ambient class has a common vertex bound. Thus it is the largest closed subclass.

Derived here: the same ambient bound applies to every member of the union; no
unbounded union of unrelated vertex bounds is required.

Source: Fuchs and Steel, <https://arxiv.org/abs/2506.23223v3>, §3.1. -/
theorem closedCore_isClosedClass {N : Set Network} (hb : HasVertexBound N) :
    closedCore N ⊆ N ∧ IsClosedClass (closedCore N) := by
  have hsub : closedCore N ⊆ N := fun _ ⟨_, h, _, hx⟩ => h hx
  obtain ⟨f, hf⟩ := hb
  refine ⟨hsub, ?_, ⟨f, fun x hx => hf x (hsub hx)⟩, ?_⟩
  · rintro x y ⟨C, h, hc, hx⟩ hxy
    exact ⟨C, h, hc, hc.1 hx hxy⟩
  · rintro x Y y ⟨C, h, hc, hx⟩ hxy
    exact ⟨C, h, hc, hc.2.2 hx hxy⟩

/-- If a closed class omits a network, none of its members admits that network as
an induced restriction.

Source: Fuchs and Steel, <https://arxiv.org/abs/2506.23223v3>, proof of Proposition 2.1. -/
theorem not_mem_of_missing_restriction {C : Set Network} (hc : IsClosedClass C)
    {N M : Network} {Y : Finset ℕ} (hM : M ∉ C) (h : IsRestriction N Y M) : N ∉ C :=
  fun hN => hM (hc.2.2 hN h)

/-- A proper closed subclass with a nonzero limiting proportion rules out tightness.

Derived here from uniqueness of limits in `ℝ`.

Source: Fuchs and Steel, <https://arxiv.org/abs/2506.23223v3>, §3.2 and Proposition 4.6. -/
theorem not_tight_of_nonzero_limit {C N : Set Network} (hsub : C ⊆ N) (hc : IsClosedClass C)
    (hne : C ≠ N) {r : ℝ} (hr : r ≠ 0) (hlim : Tendsto (proportion C N) atTop (𝓝 r)) :
    ¬ IsTight N := by
  intro ht
  rcases ht.2.2 C hsub hc with h | h
  · exact hne h
  · exact hr (tendsto_nhds_unique hlim h)

end Domains.Biology.Phylogenetics.ClosedNetworkClasses
