/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.NetworkMoves
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Basic.Finite.Sum

/-!
# Tiers and moves of unrooted binary phylogenetic networks

The states are finite connected simple graphs, up to isomorphism fixing every taxon label.
Internal vertices are not labelled. The cycle rank determines the vertex count at fixed leaf set.
Triangle expansion raises this rank by one, so connectivity by nearest-neighbor interchanges
within every tier suffices for connectivity of the whole space.
-/

@[expose] public section

universe u

namespace Phylogenetics

/-- An unrooted binary network on `X` is a finite connected simple graph with distinct leaves
labelled by `X`, each labelled vertex of degree one and every unlabelled vertex of degree three.

Sources: Huber, Moulton and Wu, arXiv:1601.01788, §§1–2. -/
structure UnrootedNetwork (X : Type u) where
  /-- The vertices, including both the taxa and the unlabelled vertices. -/
  Vertex : Type u
  [finite : Finite Vertex]
  /-- The underlying simple undirected graph. -/
  graph : SimpleGraph Vertex
  /-- Every pair of vertices can be joined by a walk. -/
  connected : graph.Connected
  /-- The embedding assigning a distinct leaf to each taxon. -/
  leaf : X ↪ Vertex
  /-- A taxon labels a vertex of degree one. -/
  leaf_degree (x : X) : Nat.card (graph.neighborSet (leaf x)) = 1
  /-- Each vertex without a taxon label has degree three. -/
  internal_degree (v : Vertex) (hv : v ∉ Set.range leaf) : Nat.card (graph.neighborSet v) = 3

attribute [instance] UnrootedNetwork.finite

namespace UnrootedNetwork

variable {X : Type u}

/-- The reticulation number of a finite connected unrooted network is its cycle rank,
`|E| + 1 - |V|`.

Sources: Huber, Moulton and Wu, arXiv:1601.01788, §5 (tier index, expressed as cycle rank). -/
noncomputable def reticulation (N : UnrootedNetwork X) : ℕ :=
  Nat.card N.graph.edgeSet + 1 - Nat.card N.Vertex

/-- Every finite connected unrooted binary network on `X` satisfies
`|V| + 2 = 2 (|X| + r)`, where `r = |E| + 1 - |V|` is its reticulation number.

Sources: Huber, Moulton and Wu, arXiv:1601.01788, §5, `2(|X| - 1 + i)` vertices in tier `i`;
the cycle-rank form follows from the degree sum. -/
theorem card_vertex_add_two (N : UnrootedNetwork X) :
    Nat.card N.Vertex + 2 = 2 * (Nat.card X + N.reticulation) := by
  classical
  let := Fintype.ofFinite N.Vertex
  let : Finite X := Finite.of_injective N.leaf N.leaf.injective
  let := Fintype.ofFinite X
  let L : Finset N.Vertex := Finset.univ.image N.leaf
  have hL : L.card = Fintype.card X := by simp [L, Finset.card_image_of_injective, N.leaf.injective]
  have hd (v : N.Vertex) : N.graph.degree v + (if v ∈ L then 2 else 0) = 3 := by
    by_cases hv : v ∈ L
    · obtain ⟨x, rfl⟩ : v ∈ Set.range N.leaf := by simpa [L] using hv
      have h := N.leaf_degree x
      rw [Nat.card_eq_fintype_card, SimpleGraph.card_neighborSet_eq_degree] at h
      simp [h, hv]
    · have h := N.internal_degree v (by simpa [L] using hv)
      rw [Nat.card_eq_fintype_card, SimpleGraph.card_neighborSet_eq_degree] at h
      simp [h, hv]
  have hs := Finset.sum_congr (s₁ := (Finset.univ : Finset N.Vertex)) rfl (fun v _ => hd v)
  simp only [Finset.sum_add_distrib, N.graph.sum_degrees_eq_twice_card_edges,
    Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
    N.graph.edgeFinset_card, hL] at hs
  have hs' : 2 * Fintype.card N.graph.edgeSet + Fintype.card X * 2 =
      Fintype.card N.Vertex * 3 := by exact_mod_cast hs
  have hc := N.connected.card_vert_le_card_edgeSet_add_one
  simp only [reticulation, Nat.card_eq_fintype_card] at hc ⊢
  omega

/-- Two unrooted binary networks with the same leaf set have the same vertex count exactly when
 their reticulation numbers agree.

Sources: Huber, Moulton and Wu, arXiv:1601.01788, §5 (tiers). -/
theorem card_vertex_eq_iff (N M : UnrootedNetwork X) :
    Nat.card N.Vertex = Nat.card M.Vertex ↔ N.reticulation = M.reticulation := by
  have := N.card_vertex_add_two
  have := M.card_vertex_add_two
  omega

private theorem exists_internal (N : UnrootedNetwork X) (hX : 3 ≤ Nat.card X) :
    ∃ v : N.Vertex, v ∉ Set.range N.leaf := by
  by_contra! h
  have eq := Nat.card_congr (Equiv.ofBijective N.leaf ⟨N.leaf.injective, h⟩)
  have := N.card_vertex_add_two
  omega

/-- If `v` is an unlabelled vertex of a network on `X`, its triangle expansion replaces `v` by
three pairwise adjacent tips, attaching each old neighbor to its own tip. Every leaf label stays
on its old vertex. Distinct external neighbors make the inserted triangle isolated.

Sources: Huber, Moulton and Wu, arXiv:1601.01788, §1, Figure 3 (`Δ⁺`). -/
def expand (N : UnrootedNetwork X) (v : N.Vertex) (hv : v ∉ Set.range N.leaf) :
    UnrootedNetwork X where
  Vertex := {w : N.Vertex // w ≠ v} ⊕ N.graph.neighborSet v
  graph := N.graph.expandToClique v
  connected := N.connected.expandToClique v <| by
    obtain ⟨⟨w⟩, _⟩ := (Nat.card_pos_iff (α := N.graph.neighborSet v)).mp
      (by rw [N.internal_degree v hv]; decide)
    exact ⟨w.val, w.property⟩
  leaf := ⟨fun x => .inl ⟨N.leaf x, fun he => hv ⟨x, he⟩⟩, fun _ _ h =>
    N.leaf.injective (congrArg Subtype.val (Sum.inl.inj h))⟩
  leaf_degree x := (N.graph.card_neighborSet_expandToClique_inl v _).trans (N.leaf_degree x)
  internal_degree
    | .inl z, hz => (N.graph.card_neighborSet_expandToClique_inl v z).trans <| N.internal_degree _
        (by rintro ⟨x, hx⟩; exact hz ⟨x, congrArg Sum.inl (Subtype.ext hx)⟩)
    | .inr j, _ => (N.graph.card_neighborSet_expandToClique_inr v j).trans (N.internal_degree v hv)

/-- Expanding any unlabelled vertex of a finite connected unrooted binary network adds exactly
one to its reticulation number.

Sources: Huber, Moulton and Wu, arXiv:1601.01788, §5 and Figure 3. -/
theorem reticulation_expand (N : UnrootedNetwork X) (v : N.Vertex) (hv : v ∉ Set.range N.leaf) :
    (N.expand v hv).reticulation = N.reticulation + 1 := by
  classical
  let := Fintype.ofFinite N.Vertex
  have hn : Nat.card (N.expand v hv).Vertex = Nat.card N.Vertex + 2 := by
    change Nat.card ({w : N.Vertex // w ≠ v} ⊕ N.graph.neighborSet v) = _
    rw [Nat.card_sum, N.internal_degree v hv, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Fintype.card_subtype_compl (fun w => w = v), Fintype.card_subtype_eq]
    have hpos : 0 < Fintype.card N.Vertex := Fintype.card_pos_iff.mpr ⟨v⟩
    omega
  have := (N.expand v hv).card_vertex_add_two
  have := N.card_vertex_add_two
  omega

/-- The network space on `X` consists of networks modulo graph isomorphisms that preserve the
leaf labelled by each `x : X`; internal vertex names carry no information.

Sources: Huber, Moulton and Wu, arXiv:1601.01788, §5, network space. -/
def Shape (X : Type u) := Quot (fun N M : UnrootedNetwork X =>
  ∃ e : N.graph ≃g M.graph, ∀ x : X, e (N.leaf x) = M.leaf x)

/-- The point of network space represented by the finite leaf-labelled network `N`.

Sources: Huber, Moulton and Wu, arXiv:1601.01788, §5. -/
def shape (N : UnrootedNetwork X) : Shape X := Quot.mk _ N

/-- Two points of network space differ by one NNI when they have representatives `N,M` and a
bijection of their vertices preserving each leaf label, under which the two graphs differ only
by an interchange `a-b-c-d ↦ a-c-b-d` with the two inserted edges previously absent.

Sources: Huber, Moulton and Wu, arXiv:1601.01788, §1, Figure 1(ii). -/
def NNI (s t : Shape X) : Prop :=
  ∃ N M : UnrootedNetwork X, s = N.shape ∧ t = M.shape ∧
    ∃ e : N.Vertex ≃ M.Vertex, (∀ x, e (N.leaf x) = M.leaf x) ∧
      N.graph.IsNNI (M.graph.comap e)

/-- A positive triangle step between two network shapes expands one unlabelled vertex of a
representative of the first into a triangle, producing a representative of the second.

Sources: Huber, Moulton and Wu, arXiv:1601.01788, §1, Figure 3. -/
def Triangle (s t : Shape X) : Prop :=
  ∃ (N : UnrootedNetwork X) (v : N.Vertex) (hv : v ∉ Set.range N.leaf),
    s = N.shape ∧ t = (N.expand v hv).shape

/-- A network step is one NNI, one triangle expansion, or the inverse of one triangle expansion
(the contraction of an isolated triangle).

Sources: Huber, Moulton and Wu, arXiv:1601.01788, §§1–2 and Figure 3. -/
def Move (s t : Shape X) : Prop := NNI s t ∨ Triangle s t ∨ Triangle t s

private theorem pad (N : UnrootedNetwork X) (hX : 3 ≤ Nat.card X) (k : ℕ) :
    ∃ M : UnrootedNetwork X, M.reticulation = N.reticulation + k ∧
      Relation.ReflTransGen Triangle N.shape M.shape := by
  induction k with
  | zero => exact ⟨N, by omega, .refl⟩
  | succ k ih =>
    obtain ⟨M, hr, hp⟩ := ih
    obtain ⟨v, hv⟩ := M.exists_internal hX
    refine ⟨M.expand v hv, ?_, hp.tail ⟨M, v, hv, rfl, rfl⟩⟩
    rw [reticulation_expand, hr]
    omega

/-- For a fixed taxon set `X` of at least three elements, suppose NNI paths connect every pair
of unrooted binary networks on `X` with equal vertex count. Then every pair on `X`, with no
restriction on vertex count, is connected by NNI and triangle moves. The proof expands to a
common tier and reverses the expansions at the other end.

Sources: Huber, Moulton and Wu, arXiv:1601.01788, Theorems 3–4 and §5; the implication via
upward triangle expansions is derived here. -/
theorem moves_connected_of_nni_connected (hX : 3 ≤ Nat.card X)
    (htier : ∀ A B : UnrootedNetwork X, Nat.card A.Vertex = Nat.card B.Vertex →
      Relation.ReflTransGen NNI A.shape B.shape) (N M : UnrootedNetwork X) :
    Relation.ReflTransGen Move N.shape M.shape := by
  obtain ⟨A, hA, p⟩ := N.pad hX M.reticulation
  obtain ⟨B, hB, q⟩ := M.pad hX N.reticulation
  have eq := (A.card_vertex_eq_iff B).mpr (by omega)
  have left := Relation.ReflTransGen.mono (p := @Move X) (fun _ _ h => Or.inr (Or.inl h)) _ _ p
  have mid := Relation.ReflTransGen.mono (p := @Move X) (fun _ _ h => Or.inl h) _ _ (htier A B eq)
  have rev {a b : Shape X} (r : Relation.ReflTransGen Triangle a b) :
      Relation.ReflTransGen Move b a := by
    induction r with
    | refl => exact .refl
    | tail _ h ih => exact (Relation.ReflTransGen.single (r := @Move X) (Or.inr (Or.inr h))).trans ih
  exact left.trans (mid.trans (rev q))

end UnrootedNetwork
end Phylogenetics
