/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Phylogenetics.UnrootedNetworkMoves
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Fintype.Powerset

/-!
# A two-leaf exception to cross-tier connectivity

In the simple, unrooted, binary model of Fischer and Francis, the edge joining two labelled leaves
has no move at all. The same leaves support a tier-two network: add the chords `ac` and `bd` to
`x-a-b-c-d-y`. Thus the conclusion of Theorem 4.4 does not hold for all leaf sets of size at
least two. This is not a counterexample to connectivity *within* a tier (Theorem 4.1).

All vertex numberings are auxiliary. The move relations allow arbitrary renumbering that preserves
the leaf labels, and the terminal network of a sequence is compared up to labelled isomorphism.
-/

@[expose] public section

namespace Domains.Biology.Phylogenetics.UnrootedNetwork

open SimpleGraph

/-- Cut formulation of properness for a finite connected simple graph with at least two distinct
labelled leaves: every nonempty set of vertices containing no leaf has an edge to its exterior
avoiding any one prescribed exterior endpoint. Equivalently its exterior neighbours number at
least two. A leafless component after a cut vertex or cut edge violates this condition;
conversely, deleting the sole exterior neighbour separates a leafless component from a remaining
leaf (at least one leaf survives). Here `leaf` lists the labelled vertices.

Sources: M. Fischer and A. Francis, *The space of tree-based phylogenetic networks*,
arXiv:1910.05679, §2 (proper networks). -/
def IsProper {n m : ℕ} (G : SimpleGraph (Fin m)) (leaf : Fin n → Fin m) : Prop :=
  ∀ s : Finset (Fin m), s.Nonempty → (∀ i, leaf i ∉ s) → ∀ v : Fin m,
    ∃ a ∈ s, ∃ b ∉ s, b ≠ v ∧ G.Adj a b

/-- A support tree `T` of the simple graph `G`, both on the same finite vertex set, is a spanning
subgraph which is a tree and whose degree-one vertices are exactly the vertices listed by `leaf`.
Vertices of degree two in the support tree are allowed.

Sources: M. Fischer and A. Francis, *The space of tree-based phylogenetic networks*,
arXiv:1910.05679, §2 (support trees). -/
def IsSupportTree {n m : ℕ} (G T : SimpleGraph (Fin m)) (leaf : Fin n → Fin m) : Prop :=
  T ≤ G ∧ T.IsTree ∧ ∀ v, (T.neighborSet v).ncard = 1 ↔ ∃ i, leaf i = v

/-- An unrooted binary tree-based network with `n ≥ 2` labelled leaves. Its finite simple graph
is connected (it contains a spanning tree), has degree one precisely at the injectively labelled
vertices and degree three elsewhere, is proper under single edge or vertex cuts, and admits a
support tree. Numbering the vertices does not fix their identities across a move.

Sources: M. Fischer and A. Francis, *The space of tree-based phylogenetic networks*,
arXiv:1910.05679, §2 (standing hypotheses, binary networks, properness and tree-basedness). -/
structure Network (n : ℕ) where
  /-- Number of vertices, including the leaves. -/
  order : ℕ
  /-- The underlying unrooted simple graph. -/
  graph : SimpleGraph (Fin order)
  /-- The vertex carrying each leaf label. -/
  leaf : Fin n ↪ Fin order
  /-- At least two leaf labels. -/
  two_le : 2 ≤ n
  /-- Each degree is one or three, and the labels cover exactly the degree-one vertices. -/
  binary : ∀ v, ((graph.neighborSet v).ncard = 1 ∨ (graph.neighborSet v).ncard = 3) ∧
    ((graph.neighborSet v).ncard = 1 ↔ ∃ i, leaf i = v)
  /-- No cut edge or cut vertex separates off a leafless component. -/
  proper : IsProper graph leaf
  /-- A spanning tree with precisely the network's leaves exists. -/
  treeBased : ∃ T, IsSupportTree graph T leaf

/-- The tier of a finite unrooted binary tree-based network is `|E| + 1 - |V|`: retaining a
spanning tree retains exactly `|V| - 1` edges, so this counts the edges deleted to leave a tree.

Sources: M. Fischer and A. Francis, *The space of tree-based phylogenetic networks*,
arXiv:1910.05679, §2 (tier). -/
noncomputable def Network.tier {n : ℕ} (N : Network n) : ℕ :=
  N.graph.edgeSet.ncard + 1 - N.order

/-- A legal step on unrooted binary tree-based networks on the same leaf labels is an NNI, a
triangle expansion, or the inverse of a triangle expansion (a legal contraction).

Sources: M. Fischer and A. Francis, *The space of tree-based phylogenetic networks*,
arXiv:1910.05679, §2 and Theorem 4.4 (move set). -/
def Move {n : ℕ} (N M : Network n) : Prop :=
  IsNNIStep N.graph M.graph N.leaf M.leaf ∨ IsTriangleExpansion N.graph M.graph N.leaf M.leaf ∨
    IsTriangleExpansion M.graph N.graph M.leaf N.leaf

/-- Two unrooted binary tree-based networks on the same leaf labels are joined when a finite
sequence of zero or more legal moves leads from the first to a network isomorphic to the second
by an isomorphism preserving each label. Each intermediate network is itself tree-based.

Sources: M. Fischer and A. Francis, *The space of tree-based phylogenetic networks*,
arXiv:1910.05679, Theorem 4.4 (connectivity under NNI and triangle moves). -/
def Joined {n : ℕ} (N M : Network n) : Prop :=
  ∃ P, Relation.ReflTransGen Move N P ∧ ∃ f : P.graph ≃g M.graph, ∀ i, f (P.leaf i) = M.leaf i

/-- The single edge, with its two endpoints distinctly labelled, is a proper unrooted binary
phylogenetic network and is its own support tree.

Sources: M. Fischer and A. Francis, *The space of tree-based phylogenetic networks*,
arXiv:1910.05679, §2 (definitions); two-leaf example derived here. -/
def singleEdge : Network 2 where
  order := 2
  graph := pathGraph 2
  leaf := Function.Embedding.refl _
  two_le := le_rfl
  binary := by simp only [ncard_neighborSet]; decide
  proper := by
    intro s hs h
    obtain ⟨v, hv⟩ := hs
    exact False.elim (h v hv)
  treeBased := ⟨pathGraph 2, le_rfl, isTree_pathGraph_add_one 1, by
    simp only [ncard_neighborSet]; decide⟩

/-- The path `x-a-b-c-d-y` with the two additional edges `ac,bd`, in that vertex order, is a
proper unrooted binary network with precisely the two labelled leaves `x,y`. The five path
edges alone form a support tree.

Sources: M. Fischer and A. Francis, *The space of tree-based phylogenetic networks*,
arXiv:1910.05679, §2 (definitions); chorded-path example derived here. -/
def twoLeafDiamond : Network 2 where
  order := 6
  graph := pathGraph 6 ⊔
    fromEdgeSet (↑({s(1, 3), s(2, 4)} : Finset (Sym2 (Fin 6))) : Set (Sym2 (Fin 6)))
  leaf := ⟨fun i => if i = 0 then 0 else 5, by decide⟩
  two_le := le_rfl
  binary := by simp only [ncard_neighborSet]; decide
  proper := by
    simp only [IsProper, Finset.nonempty_iff_ne_empty, sup_adj, pathGraph_adj, fromEdgeSet_adj]
    decide
  treeBased := ⟨pathGraph 6, le_sup_left, isTree_pathGraph_add_one 5, by
    simp only [ncard_neighborSet]; decide⟩

/-- The graph formed by the five consecutive edges of `x-a-b-c-d-y` is a support tree of the
six-vertex two-leaf network with additional edges `ac,bd`.

Sources: M. Fischer and A. Francis, *The space of tree-based phylogenetic networks*,
arXiv:1910.05679, §2 (support trees); explicit witness derived here. -/
theorem path_supports_twoLeafDiamond :
    IsSupportTree twoLeafDiamond.graph (pathGraph 6) twoLeafDiamond.leaf := by
  unfold twoLeafDiamond
  refine ⟨le_sup_left, isTree_pathGraph_add_one 5, ?_⟩
  simp only [ncard_neighborSet]
  decide

/-- The network consisting of one edge between two labelled leaves has tier zero.

Sources: M. Fischer and A. Francis, *The space of tree-based phylogenetic networks*,
arXiv:1910.05679, §2 (tier); calculation derived here. -/
theorem singleEdge_tier : singleEdge.tier = 0 := by
  change (pathGraph 2).edgeSet.ncard + 1 - 2 = 0
  rw [Set.ncard_eq_toFinset_card']
  decide

/-- The two-leaf path `x-a-b-c-d-y` with chords `ac,bd` has tier two.

Sources: M. Fischer and A. Francis, *The space of tree-based phylogenetic networks*,
arXiv:1910.05679, §2 (tier); calculation derived here. -/
theorem twoLeafDiamond_tier : twoLeafDiamond.tier = 2 := by
  let E : Finset (Sym2 (Fin 6)) :=
    {s(0, 1), s(1, 2), s(2, 3), s(3, 4), s(4, 5), s(1, 3), s(2, 4)}
  have pairs : ∀ a b : Fin 6, twoLeafDiamond.graph.Adj a b ↔ s(a, b) ∈ E := by
    unfold twoLeafDiamond
    dsimp only [E]
    decide
  have edges : twoLeafDiamond.graph.edgeSet = (↑E : Set (Sym2 (Fin 6))) := by
    apply Set.ext
    rintro ⟨a, b⟩
    exact pairs a b
  rw [Network.tier, edges]
  change (↑E : Set (Sym2 (Fin 6))).ncard + 1 - 6 = 2
  rw [Set.ncard_coe_finset]
  dsimp only [E]
  decide

/-- From the single edge on two labelled leaves there is no NNI, triangle expansion, or
triangle contraction to any unrooted binary tree-based network `M` on those leaves.

Sources: M. Fischer and A. Francis, *The space of tree-based phylogenetic networks*,
arXiv:1910.05679, §2 and Definition 2.2 (move rules); isolation derived here. -/
theorem singleEdge_isolated (M : Network 2) : ¬ Move singleEdge M := by
  have notCubic (v : Fin singleEdge.order) : (singleEdge.graph.neighborSet v).ncard ≠ 3 := by
    have h := (singleEdge.binary v).2.mpr ⟨v, rfl⟩
    omega
  rintro (⟨_, b, _, _, _, _, _, _, hb, _⟩ | ⟨v, hv, _⟩ | ⟨v, _, f, hf, _⟩)
  · exact notCubic b hb
  · exact notCubic v hv
  · have h := (f ⁻¹' ({v} : Set (Fin M.order))).ncard_le_card
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at h
    change (f ⁻¹' {v}).ncard ≤ 2 at h
    omega

/-- No sequence of NNI and legal triangle expansions or contractions through proper unrooted
binary tree-based networks, preserving the same two leaf labels, joins the single edge (tier
zero) to the two-leaf chorded path (tier two), even up to labelled isomorphism.

Sources: M. Fischer and A. Francis, *The space of tree-based phylogenetic networks*,
arXiv:1910.05679, Theorem 4.4; counterexample to its all-tier claim derived here. -/
theorem not_joined_singleEdge_twoLeafDiamond : ¬ Joined singleEdge twoLeafDiamond := by
  rintro ⟨P, h, f, _⟩
  obtain rfl | ⟨M, hM, _⟩ := h.cases_head
  · have hcard := Fintype.card_congr f.toEquiv
    simp only [Fintype.card_fin] at hcard
    exact (by decide : (2 : ℕ) ≠ 6) hcard
  · exact singleEdge_isolated M hM

end Domains.Biology.Phylogenetics.UnrootedNetwork
