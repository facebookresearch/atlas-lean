/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.LinearHypergraph.UniformEmbedding

/-!
# The auxiliary hypergraph of a list edge colouring problem

Let $H$ be a linear hypergraph on $V$, let $C$ be a set of colours and give every edge $e$ a
list $L(e) \subseteq C$. The auxiliary hypergraph has vertex set $E(H) \sqcup (V \times C)$ and,
for each edge $e$ and each colour $c \in L(e)$, the edge
$\{e\} \cup \{(v, c) : v \in e\}$. A matching in it is a partial proper edge colouring of $H$
from the lists: the vertex $e$ is used at most once, so $e$ receives at most one colour, and the
vertex $(v, c)$ is used at most once, so two edges at $v$ never receive the same colour $c$.
This is the auxiliary hypergraph of Kahn's method. It is used here to prove the case
$D \ge \sqrt n$ (called Theorem 4.6′ here) of Theorem 4.6 of D. Y. Kang, T. Kelly, D. Kühn,
A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász conjecture*, Ann. of Math. 198
(2023), 537–618 (arXiv:2101.04698), which the paper takes from Kahn's work.

## Main definitions

* `listAuxEdge H C (e, c)`: the auxiliary edge $\{e\} \cup \{(v, c) : v \in e\}$.
* `listAuxIndex H C L`: the pairs $(e, c)$ with $c \in L(e)$.
* `listAuxStar emb v`: the image in a larger vertex type of the edges of $H$ at $v$.

## Main results

* `isLinearFam_listAuxEdge`: the auxiliary hypergraph is linear when $H$ is.
* `mdegree_inl_listAuxEdge`, `mdegree_inr_listAuxEdge_le`: the vertex $e$ has degree $|L(e)|$
  and the vertex $(v, c)$ has degree at most $d_H(v)$.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.LinearHypergraph

open Finset

variable {V : Type*} [DecidableEq V] (H : Finset (Finset V)) (C : Type*) [DecidableEq C]

-- Auxiliary edge: for an edge $e$ of $H$ and a colour $c$, the edge
-- $\{e\} \cup \{(v, c) : v \in e\}$ on the vertex set $E(H) \sqcup (V \times C)$.
def listAuxEdge (i : H × C) : Finset (H ⊕ (V × C)) :=
  insert (Sum.inl i.1) (i.1.1.image fun v => Sum.inr (v, i.2))

-- Auxiliary index set: the pairs $(e, c)$ with $e \in H$ and $c \in L(e)$.
def listAuxIndex [Fintype C] (L : Finset V → Finset C) : Finset (H × C) :=
  univ.filter fun i => i.2 ∈ L i.1.1

variable {H C}

-- A pair $(e, c)$ is an auxiliary index exactly when $c \in L(e)$.
omit [DecidableEq V] in
theorem mem_listAuxIndex [Fintype C] {L : Finset V → Finset C} {i : H × C} :
    i ∈ listAuxIndex H C L ↔ i.2 ∈ L i.1.1 := by
  rw [listAuxIndex, mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩

-- The edge vertex $e'$ lies in the auxiliary edge of $(e, c)$ exactly when $e' = e$.
theorem inl_mem_listAuxEdge {e e' : H} {c : C} :
    (Sum.inl e' : H ⊕ (V × C)) ∈ listAuxEdge H C (e, c) ↔ e' = e := by
  rw [listAuxEdge, mem_insert, mem_image]
  constructor
  · rintro (h | ⟨v, -, h⟩)
    · exact Sum.inl.inj h
    · exact absurd h Sum.inr_ne_inl
  · rintro rfl
    exact Or.inl rfl

-- The colour vertex $(v, d)$ lies in the auxiliary edge of $(e, c)$ exactly when $v \in e$
-- and $d = c$.
theorem inr_mem_listAuxEdge {e : H} {c d : C} {v : V} :
    (Sum.inr (v, d) : H ⊕ (V × C)) ∈ listAuxEdge H C (e, c) ↔ v ∈ e.1 ∧ d = c := by
  rw [listAuxEdge, mem_insert, mem_image]
  constructor
  · rintro (h | ⟨w, hw, h⟩)
    · exact absurd h Sum.inr_ne_inl
    · obtain ⟨h1, h2⟩ := Prod.mk.inj (Sum.inr.inj h)
      rw [← h1]
      exact ⟨hw, h2.symm⟩
  · rintro ⟨hv, rfl⟩
    exact Or.inr ⟨v, hv, rfl⟩

-- Auxiliary edges are nonempty.
theorem one_le_card_listAuxEdge (i : H × C) : 1 ≤ #(listAuxEdge H C i) :=
  card_pos.2 (insert_nonempty _ _)

-- The auxiliary edge of $(e, c)$ has at most $|e| + 1$ vertices.
theorem card_listAuxEdge_le (i : H × C) : #(listAuxEdge H C i) ≤ #(i.1.1) + 1 :=
  (card_insert_le _ _).trans (Nat.add_le_add_right card_image_le 1)

-- The auxiliary hypergraph is linear: if $H$ is linear, then two distinct auxiliary edges
-- share at most one vertex. Edges $(e, c) \ne (e, c')$ share only $e$, and edges $(e, c)$,
-- $(e', c')$ with $e \ne e'$ share only vertices $(v, c)$ with $v \in e \cap e'$ and $c = c'$.
theorem isLinearFam_listAuxEdge (hH : IsLinear H) (s : Finset (H × C)) :
    IsLinearFam (listAuxEdge H C) s := by
  rintro ⟨e, c⟩ - ⟨e', c'⟩ - hne
  rw [card_le_one]
  intro x hx y hy
  rw [mem_inter] at hx hy
  by_cases hee : e = e'
  · subst hee
    have hcc : c ≠ c' := fun h => hne (by rw [h])
    have key : ∀ z, z ∈ listAuxEdge H C (e, c) → z ∈ listAuxEdge H C (e, c') →
        z = Sum.inl e := by
      rintro (z | ⟨v, d⟩) hz hz'
      · rw [inl_mem_listAuxEdge] at hz
        rw [hz]
      · rw [inr_mem_listAuxEdge] at hz hz'
        exact absurd (hz.2.symm.trans hz'.2) hcc
    rw [key x hx.1 hx.2, key y hy.1 hy.2]
  · have key : ∀ z, z ∈ listAuxEdge H C (e, c) → z ∈ listAuxEdge H C (e', c') →
        ∃ v ∈ e.1 ∩ e'.1, z = Sum.inr (v, c) := by
      rintro (z | ⟨v, d⟩) hz hz'
      · rw [inl_mem_listAuxEdge] at hz hz'
        exact absurd (hz.symm.trans hz') hee
      · rw [inr_mem_listAuxEdge] at hz hz'
        exact ⟨v, mem_inter.2 ⟨hz.1, hz'.1⟩, by rw [hz.2]⟩
    obtain ⟨v, hv, rfl⟩ := key x hx.1 hx.2
    obtain ⟨w, hw, rfl⟩ := key y hy.1 hy.2
    have hne' : e.1 ≠ e'.1 := fun h => hee (Subtype.ext h)
    rw [card_le_one.1 (hH e.1 e.2 e'.1 e'.2 hne') v hv w hw]

variable [Fintype C]

/-- The auxiliary edges containing the edge vertex $e$ are those of the pairs $(e, c)$ with
$c \in L(e)$. -/
private theorem filter_inl_listAuxIndex (L : Finset V → Finset C) (e : H) :
    (listAuxIndex H C L).filter (fun i => Sum.inl e ∈ listAuxEdge H C i) =
      (L e.1).image (fun c => (e, c)) := by
  ext ⟨e', c⟩
  rw [mem_filter, mem_listAuxIndex, inl_mem_listAuxEdge, mem_image]
  constructor
  · rintro ⟨hc, rfl⟩
    exact ⟨c, hc, rfl⟩
  · rintro ⟨c', hc', h⟩
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    subst h1
    subst h2
    exact ⟨hc', rfl⟩

-- Degree of an edge vertex: in the auxiliary hypergraph the vertex $e$ lies in exactly
-- $|L(e)|$ edges.
theorem mdegree_inl_listAuxEdge (L : Finset V → Finset C) (e : H) :
    mdegree (listAuxEdge H C) (listAuxIndex H C L) (Sum.inl e) = #(L e.1) := by
  unfold mdegree
  rw [filter_inl_listAuxIndex]
  exact card_image_of_injective _ fun c c' h => (Prod.mk.inj h).2

-- Degree of a colour vertex: in the auxiliary hypergraph the vertex $(v, d)$ lies in at
-- most $d_H(v)$ edges.
theorem mdegree_inr_listAuxEdge_le (L : Finset V → Finset C) (v : V) (d : C) :
    mdegree (listAuxEdge H C) (listAuxIndex H C L) (Sum.inr (v, d)) ≤ degree H v := by
  unfold mdegree
  rw [degree]
  apply card_le_card_of_injOn (fun i => i.1.1)
  · rintro ⟨e, c⟩ hi
    have hi' := (mem_filter.1 (mem_coe.1 hi)).2
    rw [inr_mem_listAuxEdge] at hi'
    exact mem_coe.2 (mem_filter.2 ⟨e.2, hi'.1⟩)
  · rintro ⟨e, c⟩ hi ⟨e', c'⟩ hi' h
    have h1 := (mem_filter.1 (mem_coe.1 hi)).2
    have h2 := (mem_filter.1 (mem_coe.1 hi')).2
    rw [inr_mem_listAuxEdge] at h1 h2
    have he : e = e' := Subtype.ext h
    rw [he, ← h1.2, ← h2.2]

/-- The number of edges of $H$, as elements of the subtype, that contain $v$ is at most
$d_H(v)$. -/
private theorem card_filter_coe_le_degree (v : V) :
    #((univ : Finset H).filter fun e => v ∈ e.1) ≤ degree H v := by
  rw [degree]
  apply card_le_card_of_injOn (fun e => e.1)
  · intro e he
    exact mem_coe.2 (mem_filter.2 ⟨e.2, (mem_filter.1 (mem_coe.1 he)).2⟩)
  · intro e _ e' _ h
    exact Subtype.ext h

-- Star of a vertex: for an embedding of $E(H) \sqcup (V \times C)$ into $W$, the image of
-- the set of edges of $H$ containing $v$.
def listAuxStar {W : Type*} [DecidableEq W] (emb : (H ⊕ (V × C)) ↪ W) (v : V) : Finset W :=
  ((univ : Finset H).filter fun e => v ∈ e.1).image fun e => emb (Sum.inl e)

-- The image of an edge $e \ni v$ lies in the star of $v$.
omit [DecidableEq C] [Fintype C] in
theorem mem_listAuxStar {W : Type*} [DecidableEq W] {emb : (H ⊕ (V × C)) ↪ W} {v : V}
    {e : H} (hv : v ∈ e.1) : emb (Sum.inl e) ∈ listAuxStar emb v :=
  mem_image.2 ⟨e, mem_filter.2 ⟨mem_univ e, hv⟩, rfl⟩

-- The star of $v$ has at most $d_H(v)$ elements.
omit [DecidableEq C] [Fintype C] in
theorem card_listAuxStar_le {W : Type*} [DecidableEq W] (emb : (H ⊕ (V × C)) ↪ W) (v : V) :
    #(listAuxStar emb v) ≤ degree H v :=
  card_image_le.trans (card_filter_coe_le_degree v)

end MathlibExt.Combinatorics.LinearHypergraph
