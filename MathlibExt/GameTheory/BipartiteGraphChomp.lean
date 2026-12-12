/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.SpragueGrundyValues
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Tactic

/-!
# Nim heaps for graph Chomp

The live vertex set is stored separately from the adjacency relation: an isolated vertex is
still playable until it is deleted. The last legal move wins. A position is compared with a
Nim heap by testing its disjunctive sum with every impartial game.

Source: Tirasan Khandhawit and Lynnelle Ye, [*Chomp on Graphs and Subsets*](https://arxiv.org/abs/1101.2718v1), author preprint v1, January 14, 2011, §4, Theorem 3, Table 2 and Corollary 1 (bipartite and forest nim-values).
-/

@[expose] public section

namespace MathlibExt.GameTheory.BipartiteGraphChomp

open Finset SimpleGraph MetaMathlibExt.SpragueGrundy

variable {V : Type} [Fintype V]

open Classical in
/-- **A turn removes either an edge alone or a live vertex with its incident edges.** Taking
an edge keeps both endpoints available, and taking a vertex leaves all other vertices live.

Source: Khandhawit and Ye, [*Chomp on Graphs and Subsets*](https://arxiv.org/abs/1101.2718v1), v1, January 14, 2011, §§1–2 (graph Chomp moves); a separate live set is used here. -/
noncomputable def moves (s : Finset V) (G : SimpleGraph V) : Finset (Finset V × SimpleGraph V) :=
  (G.edgeFinset.image fun e => (s, G.deleteEdges (↑({e} : Finset (Sym2 V))))) ∪
    (s.image fun v => (s.erase v, G.deleteIncidenceSet v))

private abbrev Pos (V : Type) := Finset V × SimpleGraph V
private noncomputable def rank (p : Pos V) := p.1.card + p.2.edgeSet.ncard
private noncomputable def value (p : Pos V) := p.1.card % 2 + 2 * (p.2.edgeSet.ncard % 2)

open Classical in
private lemma edge_count (G : SimpleGraph V) : G.edgeSet.ncard = G.edgeFinset.card := by
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, edgeFinset_card]

open Classical in
private lemma after_edge {G : SimpleGraph V} {e : Sym2 V} (he : e ∈ G.edgeFinset) :
    (G.deleteEdges (↑({e} : Finset _))).edgeSet.ncard + 1 = G.edgeSet.ncard := by
  rw [edge_count, edgeFinset_deleteEdges, sdiff_singleton_eq_erase, edge_count,
    card_erase_add_one he]

open Classical in
private lemma after_vertex (G : SimpleGraph V) (v : V) :
    (G.deleteIncidenceSet v).edgeSet.ncard + G.degree v = G.edgeSet.ncard := by
  rw [edgeSet_deleteIncidenceSet, Set.ncard_sdiff (G.incidenceSet_subset v)]
  have h : (G.incidenceSet v).ncard = G.degree v := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, card_incidenceSet_eq_degree]
  rw [← h]; exact Nat.sub_add_cancel (Set.ncard_le_ncard (G.incidenceSet_subset v))

private lemma rank_drop {p q : Pos V} (h : q ∈ moves p.1 p.2) : rank q < rank p := by
  classical
  rcases mem_union.mp h with h | h <;> obtain ⟨v, hv, rfl⟩ := mem_image.mp h
  · have he := after_edge hv
    dsimp [rank]; omega
  · have he := after_vertex p.2 v
    have hc := card_erase_add_one hv
    dsimp [rank]; omega

open Classical in
/-- **Normal-play graph Chomp starts with every vertex live.** The move rank is the total
number of surviving edges and vertices. A player with no available deletion loses.

Source: Khandhawit and Ye, [*Chomp on Graphs and Subsets*](https://arxiv.org/abs/1101.2718v1), v1, January 14, 2011, §§1–2 (impartial graph Chomp). -/
noncomputable def game (G : SimpleGraph V) : ImpartialGame where
  Pos := Finset V × SimpleGraph V
  eqDec := inferInstance
  moves p := moves p.1 p.2
  rank p := p.1.card + p.2.edgeSet.ncard
  rank_lt := by intro p q h; exact rank_drop h
  start := (univ, G)

-- Only live vertices enter the handshaking argument; the ambient type retains deleted labels.
open Classical in
private lemma find_even {s : Finset V} (G : SimpleGraph V) (hs : G.support ⊆ ↑s)
    (hv : s.card % 2 = 1) : ∃ v ∈ s, G.degree v % 2 = 0 := by
  by_contra! hn
  have hsum : ∑ v ∈ s, G.degree v = 2 * G.edgeFinset.card := by
    rw [← G.sum_degrees_eq_twice_card_edges]
    exact sum_subset (subset_univ _) (fun v _ h => (G.degree_eq_zero_iff_notMem_support v).2
      (fun h' => h (hs h')))
  have hmod := sum_nat_mod s 2 (fun v => G.degree v)
  have hall : ∑ v ∈ s, G.degree v % 2 = s.card := calc
    _ = ∑ _v ∈ s, 1 := sum_congr rfl fun v h => by have := hn v h; omega
    _ = _ := by simp
  rw [hsum, hall, hv] at hmod
  omega

open Classical in
private lemma find_odd {s : Finset V} (G : SimpleGraph V) (hG : G.IsBipartite)
    (hs : G.support ⊆ ↑s) (he : G.edgeSet.ncard % 2 = 1) : ∃ v ∈ s, G.degree v % 2 = 1 := by
  obtain ⟨l, r, h⟩ := G.isBipartite_iff_exists_isBipartiteWith.mp hG
  have hc : G.IsBipartiteWith (↑l.toFinset) (↑r.toFinset) := by simpa using h
  have hsum := isBipartiteWith_sum_degrees_eq_card_edges hc
  by_contra! hn
  have hall : ∑ v ∈ l.toFinset, G.degree v % 2 = 0 := by
    apply sum_eq_zero; intro v _
    by_cases hv : v ∈ s
    · have := hn v hv; omega
    · rw [(G.degree_eq_zero_iff_notMem_support v).2 (fun h => hv (hs h))]; rfl
  have hmod := sum_nat_mod l.toFinset 2 (fun v => G.degree v)
  rw [hsum, ← edge_count, he, hall] at hmod
  omega

private lemma preserve {p q : Pos V} (hb : p.2.IsBipartite) (hs : p.2.support ⊆ ↑p.1)
    (hm : q ∈ moves p.1 p.2) : q.2.IsBipartite ∧ q.2.support ⊆ ↑q.1 := by
  classical
  rcases mem_union.mp hm with h | h <;> obtain ⟨v, hv, rfl⟩ := mem_image.mp h
  · exact ⟨hb.mono_left (deleteEdges_le _), (support_mono (deleteEdges_le _)).trans hs⟩
  · refine ⟨hb.mono_left (p.2.deleteIncidenceSet_le v), fun w hw => mem_erase.mpr ⟨?_, ?_⟩⟩
    · obtain ⟨y, hy⟩ := (mem_support _).mp hw
      exact (deleteIncidenceSet_adj.mp hy).2.1
    · exact hs (support_mono (p.2.deleteIncidenceSet_le v) hw)

private lemma avoid {p q : Pos V} (hm : q ∈ moves p.1 p.2) : value q ≠ value p := by
  classical
  rcases mem_union.mp hm with h | h <;> obtain ⟨v, hv, rfl⟩ := mem_image.mp h
  · have he := after_edge hv
    dsimp [value]; omega
  · have hc := card_erase_add_one hv
    dsimp [value]; omega

private lemma reach (s : Finset V) (G : SimpleGraph V) (hb : G.IsBipartite) (hs : G.support ⊆ ↑s)
    (k : ℕ) (hk : k < value (s, G)) : ∃ q ∈ moves s G, value q = k := by
  classical
  change k < s.card % 2 + 2 * (G.edgeSet.ncard % 2) at hk
  by_cases hpar : k % 2 = s.card % 2
  · have he : G.edgeSet.ncard % 2 = 1 := by omega
    obtain ⟨e, he'⟩ := card_pos.mp (show 0 < G.edgeFinset.card by rw [← edge_count]; omega)
    refine ⟨_, mem_union_left _ (mem_image_of_mem _ he'), ?_⟩
    have h := after_edge he'
    dsimp [value]; omega
  · by_cases hlow : k < 2 ∧ G.edgeSet.ncard % 2 = 1
    · obtain ⟨v, hv, ho⟩ := find_odd G hb hs hlow.2
      refine ⟨_, mem_union_right _ (mem_image_of_mem _ hv), ?_⟩
      have he := after_vertex G v
      have hc := card_erase_add_one hv
      dsimp [value]; omega
    · have hv : s.card % 2 = 1 := by omega
      obtain ⟨v, hv', ho⟩ := find_even G hs hv
      refine ⟨_, mem_union_right _ (mem_image_of_mem _ hv'), ?_⟩
      have he := after_vertex G v
      have hc := card_erase_add_one hv'
      dsimp [value]; omega

/-- **Two parity bits determine the Nim heap of any bipartite board.** If $G$ is a finite
simple bipartite graph with $v$ vertices and $e$ edges, graph Chomp on $G$ is equivalent in
normal play to a heap of size $(v\bmod2)+2(e\bmod2)$. Isolated vertices count toward $v$.

Source: Tirasan Khandhawit and Lynnelle Ye, [*Chomp on Graphs and Subsets*](https://arxiv.org/abs/1101.2718v1), author preprint v1, January 14, 2011, §4, Theorem 3 and Table 2 (full nim-value). -/
theorem bipartite_nimber (G : SimpleGraph V) (hb : G.IsBipartite) :
    MetaMathlibExt.SpragueGrundy.Equiv (game G)
      (nimHeap (Fintype.card V % 2 + 2 * (G.edgeSet.ncard % 2))) := by
  classical
  have aux (p : (game G).Pos) (hB : p.2.IsBipartite) (hs : p.2.support ⊆ ↑p.1) :
      MetaMathlibExt.SpragueGrundy.Equiv {game G with start := p} (nimHeap (value p)) := by
    induction p using (wfRel (game G)).induction with
    | h p ih =>
      let H := {game G with start := p}
      obtain ⟨n, hn⟩ := sprague_grundy H
      obtain ⟨ha, hr⟩ := MetaMathlibExt.spragueGrundyValue_eq_mex_options H n hn
      rcases lt_trichotomy n (value p) with hlt | heq | hgt
      · obtain ⟨q, hq, hval⟩ := reach p.1 p.2 hB hs n hlt
        obtain ⟨hB', hs'⟩ := preserve hB hs hq
        exact (ha q hq (hval ▸ ih q hq hB' hs')).elim
      · exact heq ▸ hn
      · obtain ⟨q, hq, he⟩ := hr _ hgt
        obtain ⟨hB', hs'⟩ := preserve hB hs hq
        have eq := (MetaMathlibExt.equiv_nimHeap_iff_eq_of_equiv_nimHeap (ih q hq hB' hs') _).mp he
        exact (avoid hq eq.symm).elim
  simpa [value, game] using aux (univ, G) hb (fun _ _ => mem_univ _)

/-- **For a forest the component count supplies the edge parity bit.** With $v$ vertices and
$c$ connected components, the heap size is $(v\bmod2)+2((v+c)\bmod2)$. This includes the empty
forest and singleton components.

Source: Khandhawit and Ye, [*Chomp on Graphs and Subsets*](https://arxiv.org/abs/1101.2718v1), v1, January 14, 2011, §4, Corollary 1 (forest specialization). -/
theorem forest_nimber (G : SimpleGraph V) (h : G.IsAcyclic) :
    MetaMathlibExt.SpragueGrundy.Equiv (game G) (nimHeap (Fintype.card V % 2 +
      2 * ((Fintype.card V + Nat.card G.ConnectedComponent) % 2))) := by
  have hc := h.ncard_edgeSet_add_card_connectedComponent
  rw [Nat.card_eq_fintype_card (α := V)] at hc
  have he : G.edgeSet.ncard % 2 = (Fintype.card V + Nat.card G.ConnectedComponent) % 2 := by omega
  simpa only [← he] using bipartite_nimber G h.isBipartite

end MathlibExt.GameTheory.BipartiteGraphChomp
