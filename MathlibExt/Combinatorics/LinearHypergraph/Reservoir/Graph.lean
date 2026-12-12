/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.LinearHypergraph.Family
import MathlibExt.Combinatorics.LinearHypergraph.LargeEdges.Useful
import MathlibExt.Combinatorics.SimpleGraph.GFFactor

/-!
# Degrees and edge counts in graph parts of hypergraphs

Elementary facts about graphs `R : Finset (Finset V)` whose edges all have two vertices, used for
the reservoirs of Section 10 of D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus,
*A proof of the Erdős–Faber–Lovász conjecture*, Ann. of Math. 198 (2023), 537–618
(arXiv:2101.04698).

## Main results

* `degree_eq_card_nbr`: in a graph, $d_R(v) = |N_R(v)|$.
* `injOn_pair_left`, `injOn_pair_product`: the maps $u \mapsto \{u, v\}$ and
  $(s, t) \mapsto \{s, t\}$ are injective where needed.
* `IsLinear.degree_twoEdges_add_two_mul_le`: for a vertex $w$ of a linear hypergraph,
  $d_{H^{(2)}}(w) + 2 |\{e \ni w : |e| \ge 3\}| \le n - 1$.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.LinearHypergraph

open Finset

variable {V : Type*} [DecidableEq V]

/-- **Injectivity of $u \mapsto \{u, v\}$.** It is injective on every set not containing $v$. -/
theorem injOn_pair_left {S : Finset V} {v : V} (hv : v ∉ S) :
    Set.InjOn (fun u => ({u, v} : Finset V)) S := by
  intro u hu u' _ h
  have h' : ({u, v} : Finset V) = {u', v} := h
  have hu' : u ∈ ({u', v} : Finset V) := h' ▸ mem_insert_self u {v}
  rcases mem_insert.1 hu' with h1 | h1
  · exact h1
  · exact absurd (mem_singleton.1 h1 ▸ hu) hv

/-- **Injectivity of $(s, t) \mapsto \{s, t\}$.** It is injective on $S \times T$ for disjoint
$S$ and $T$. -/
theorem injOn_pair_product {S T : Finset V} (hST : Disjoint S T) :
    Set.InjOn (fun p : V × V => ({p.1, p.2} : Finset V)) (S ×ˢ T : Finset (V × V)) := by
  intro p hp q hq h
  have h' : ({p.1, p.2} : Finset V) = {q.1, q.2} := h
  rw [coe_product, Set.mem_prod, mem_coe, mem_coe] at hp hq
  have h1 : p.1 ∈ ({q.1, q.2} : Finset V) := h' ▸ mem_insert_self _ _
  have h2 : p.2 ∈ ({q.1, q.2} : Finset V) := h' ▸ mem_insert_of_mem (mem_singleton_self _)
  have e1 : p.1 = q.1 := by
    rcases mem_insert.1 h1 with h1 | h1
    · exact h1
    · exact absurd (mem_singleton.1 h1 ▸ hp.1) (disjoint_right.1 hST hq.2)
  have e2 : p.2 = q.2 := by
    rcases mem_insert.1 h2 with h2 | h2
    · exact absurd (h2 ▸ hp.2) (disjoint_left.1 hST hq.1)
    · exact mem_singleton.1 h2
  exact Prod.ext e1 e2

variable [Fintype V]

/-- In a graph, a vertex is not its own neighbour. -/
theorem notMem_nbr_self {R : Finset (Finset V)} (hR : ∀ e ∈ R, e.card = 2) (v : V) :
    v ∉ nbr R v := by
  intro h
  exact ne_of_pair_mem hR (mem_nbr.1 h) rfl

/-- **Degree in a graph.** In a graph $R$ (all edges of size two), $d_R(v) = |N_R(v)|$. -/
theorem degree_eq_card_nbr {R : Finset (Finset V)} (hR : ∀ e ∈ R, e.card = 2) (v : V) :
    degree R v = (nbr R v).card := by
  have hset : R.filter (fun e => v ∈ e) = (nbr R v).image fun u => ({u, v} : Finset V) := by
    ext e
    simp only [mem_filter, mem_image, mem_nbr]
    constructor
    · rintro ⟨he, hve⟩
      obtain ⟨y, -, rfl⟩ := exists_eq_pair_of_card_eq_two (hR e he) hve
      exact ⟨y, by rwa [pair_comm], pair_comm _ _⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨hu, mem_insert_of_mem (mem_singleton_self v)⟩
  rw [degree, hset, card_image_of_injOn (injOn_pair_left (notMem_nbr_self hR v))]

/-- In a graph, every degree is at most $n - 1$. -/
theorem degree_le_card_sub_one {R : Finset (Finset V)} (hR : ∀ e ∈ R, e.card = 2) (v : V) :
    degree R v ≤ Fintype.card V - 1 := by
  rw [degree_eq_card_nbr hR]
  calc (nbr R v).card ≤ (univ.erase v).card :=
        card_le_card fun u hu => mem_erase.2 ⟨fun h => notMem_nbr_self hR v (h ▸ hu), mem_univ _⟩
    _ = Fintype.card V - 1 := by rw [card_erase_of_mem (mem_univ _), card_univ]

omit [Fintype V] in
/-- Degrees are monotone in the hypergraph. -/
theorem degree_mono {A B : Finset (Finset V)} (h : A ⊆ B) (v : V) : degree A v ≤ degree B v :=
  card_le_card (filter_subset_filter _ h)

omit [Fintype V] in
/-- Degrees add over disjoint unions. -/
theorem degree_union_of_disjoint {A B : Finset (Finset V)} (h : Disjoint A B) (v : V) :
    degree (A ∪ B) v = degree A v + degree B v := by
  unfold degree
  rw [filter_union]
  exact card_union_eq_card_add_card.2 (disjoint_filter_filter h)

omit [Fintype V] in
/-- Degrees are subadditive over unions. -/
theorem degree_union_le (A B : Finset (Finset V)) (v : V) :
    degree (A ∪ B) v ≤ degree A v + degree B v := by
  unfold degree
  rw [filter_union]
  exact card_union_le _ _

/-- **Graph part and larger edges at a vertex.** For a vertex $w$ of a linear hypergraph $H$,
$d_{H^{(2)}}(w) + 2 |\{e \in H : w \in e, |e| \ge 3\}| \le n - 1$. -/
theorem IsLinear.degree_twoEdges_add_two_mul_le {H : Finset (Finset V)} (hH : IsLinear H)
    (w : V) :
    degree (twoEdges id H) w + 2 * (H.filter fun e => w ∈ e ∧ 3 ≤ e.card).card ≤
      Fintype.card V - 1 := by
  have hsum := hH.sum_card_sub_one_le_of_forall_mem (filter_subset (fun e => w ∈ e) H)
    (w := w) (fun g hg => (mem_filter.1 hg).2) (univ.erase w)
    (fun g _ x hx => mem_erase.2 ⟨ne_of_mem_erase hx, mem_univ _⟩)
  rw [card_erase_of_mem (mem_univ _), card_univ] at hsum
  have hsplit : (H.filter fun e => w ∈ e ∧ e.card = 2) ∪
      (H.filter fun e => w ∈ e ∧ 3 ≤ e.card) ⊆ H.filter fun e => w ∈ e := by
    intro e he
    simp only [mem_union, mem_filter] at he ⊢
    rcases he with he | he
    · exact ⟨he.1, he.2.1⟩
    · exact ⟨he.1, he.2.1⟩
  have hdisj : Disjoint (H.filter fun e => w ∈ e ∧ e.card = 2)
      (H.filter fun e => w ∈ e ∧ 3 ≤ e.card) := by
    rw [disjoint_filter]
    intro e _ h1 h2
    omega
  have hle := sum_le_sum_of_subset (f := fun e : Finset V => e.card - 1) hsplit
  rw [sum_union hdisj] at hle
  have h2 : ∑ e ∈ H.filter (fun e => w ∈ e ∧ e.card = 2), (e.card - 1) =
      degree (twoEdges id H) w := by
    rw [sum_congr rfl (g := fun _ => 1) (fun e he => by
      rw [(mem_filter.1 he).2.2])]
    rw [sum_const, smul_eq_mul, mul_one, degree, twoEdges_id, filter_filter]
    congr 1
    apply filter_congr
    intro e _
    exact and_comm
  have h3 : 2 * (H.filter fun e => w ∈ e ∧ 3 ≤ e.card).card ≤
      ∑ e ∈ H.filter (fun e => w ∈ e ∧ 3 ≤ e.card), (e.card - 1) := by
    rw [mul_comm, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun e he => by have := (mem_filter.1 he).2.2; omega
  omega

end MathlibExt.Combinatorics.LinearHypergraph
