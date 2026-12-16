/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Matching.MaximumMatching
public import Mathlib.Combinatorics.SimpleGraph.Paths
import MathlibExt.Combinatorics.Matching.BergeLemma
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Data.List.Chain

/-!
# Edges in some but not every maximum matching

In the symmetric difference of two maximum matchings, a component containing an edge is an
alternating cycle or a path whose endpoints are free in opposite matchings. Conversely, exchanging
the edges along one of these cycles or along an even alternating path from a free vertex preserves
maximum cardinality.
-/

open SimpleGraph
open scoped symmDiff

namespace MathlibExt.Combinatorics.Matching

variable {V : Type*} {G : SimpleGraph V}

private lemma prop_ne_iff_iff_not {P Q : Prop} : (P ≠ Q) ↔ (P ↔ ¬Q) := by
  rw [ne_eq, eq_iff_iff]
  tauto

private lemma matchingDiff_le (M N : G.Subgraph) : M.spanningCoe ∆ N.spanningCoe ≤ G := by
  rw [symmDiff_def, sup_le_iff]
  exact ⟨sdiff_le.trans M.spanningCoe_le, sdiff_le.trans N.spanningCoe_le⟩

private lemma matchingDiff_adj {M N : G.Subgraph} {x y : V} :
    (M.spanningCoe ∆ N.spanningCoe).Adj x y ↔
      (M.Adj x y ∧ ¬N.Adj x y) ∨ (N.Adj x y ∧ ¬M.Adj x y) := by
  simp only [symmDiff_def, SimpleGraph.sup_adj, SimpleGraph.sdiff_adj, Subgraph.spanningCoe_adj]

private lemma matchingDiff_alternating {M N : G.Subgraph} (hM : M.IsMatching)
    (hN : N.IsMatching) : (M.spanningCoe ∆ N.spanningCoe).IsAlternating M.spanningCoe := by
  intro x a b hab ha hb
  rw [matchingDiff_adj] at ha hb
  simp only [Subgraph.spanningCoe_adj]
  rcases ha with ⟨haM, haN⟩ | ⟨haN, haM⟩ <;> rcases hb with ⟨hbM, hbN⟩ | ⟨hbN, hbM⟩
  · exact (hab (hM.eq_of_adj_left haM hbM)).elim
  · exact iff_of_true haM hbM
  · exact iff_of_false haM (not_not_intro hbM)
  · exact (hab (hN.eq_of_adj_left haN hbN)).elim

-- In a graph alternating relative to a second graph, any two distinct neighbors
-- exhaust the neighbors of their common vertex.
private lemma adj_eq_or_eq_of_alternating {H K : SimpleGraph V} (halt : H.IsAlternating K)
    {x a b c : V} (ha : H.Adj x a) (hb : H.Adj x b) (hc : H.Adj x c) (hab : a ≠ b) :
    c = a ∨ c = b := by
  by_contra! h
  have h₁ := halt hab ha hb
  have h₂ := halt h.1.symm ha hc
  have h₃ := halt h.2.symm hb hc
  tauto

-- A longest simple path containing the given edge either closes to a cycle, or
-- cannot be extended at either endpoint. In the latter case, an additional neighbor
-- of an endpoint cannot be internal to the path: it already has two path neighbors.
private lemma unique_neighbor_of_maximal_path {H K : SimpleGraph V}
    (halt : H.IsAlternating K) {e : Sym2 V} {u v : V} {p : H.Walk u v}
    (hp : p.IsPath) (he : e ∈ p.edges)
    (hmax : ∀ (x y : V) (q : H.Walk x y), q.IsPath → e ∈ q.edges → q.length ≤ p.length)
    (hnoc : ¬ ∃ (x : V) (c : H.Walk x x), c.IsCycle ∧ e ∈ c.edges) :
    ∀ x, H.Adj u x → x = p.snd := by
  intro x hx
  by_contra hn
  have hxmem : x ∈ p.support := by
    by_contra hout
    have h := hmax x v (.cons hx.symm p) (hp.cons hout) (by simp [he])
    simp at h
  by_cases hxv : x = v
  · subst x
    have hno : s(v, u) ∉ p.edges := by
      intro hm
      exact hn (hp.eq_snd_of_mem_edges (Sym2.eq_swap ▸ hm))
    exact hnoc ⟨v, .cons hx.symm p, (Walk.cons_isCycle_iff p hx.symm).2 ⟨hp, hno⟩,
      by simp [he]⟩
  obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hxmem
  have hi₀ : 0 < i := by
    by_contra! h
    have : i = 0 := by omega
    exact hx.ne (by simp [this])
  have hi₁ : i < p.length := by
    refine lt_of_le_of_ne hi (fun h ↦ hxv ?_)
    simp [h]
  have hprev : H.Adj (p.getVert i) (p.getVert (i - 1)) := by
    simpa only [Nat.sub_add_cancel (show 1 ≤ i by omega)] using
      (p.adj_getVert_succ (i := i - 1) (by omega)).symm
  have hnext := p.adj_getVert_succ hi₁
  have hne : p.getVert (i - 1) ≠ p.getVert (i + 1) := fun h ↦ by
    have := hp.getVert_injOn (show i - 1 ≤ p.length by omega)
      (show i + 1 ≤ p.length by omega) h
    omega
  rcases adj_eq_or_eq_of_alternating halt hprev hnext hx.symm hne with h | h
  · have := (hp.getVert_eq_start_iff (show i - 1 ≤ p.length by omega)).mp h.symm
    exact hn (by rw [show i = 1 by omega])
  · have := (hp.getVert_eq_start_iff (show i + 1 ≤ p.length by omega)).mp h.symm
    omega

private lemma exists_cycle_or_terminal_path [Finite V] {H K : SimpleGraph V}
    (halt : H.IsAlternating K) {e : Sym2 V} (he : e ∈ H.edgeSet) :
    (∃ (u : V) (c : H.Walk u u), c.IsCycle ∧ e ∈ c.edges) ∨
    ∃ (u v : V) (p : H.Walk u v), p.IsPath ∧ e ∈ p.edges ∧
      (∀ x, H.Adj u x → x = p.snd) ∧ (∀ x, H.Adj v x → x = p.penultimate) := by
  classical
  by_cases hc : ∃ (u : V) (c : H.Walk u u), c.IsCycle ∧ e ∈ c.edges
  · exact Or.inl hc
  refine Or.inr ?_
  let lengths := {n | ∃ (u v : V) (p : H.Walk u v), p.IsPath ∧ e ∈ p.edges ∧ p.length = n}
  have hfin : lengths.Finite := (Set.finite_le_nat (Nat.card V)).subset (by
    rintro n ⟨u, v, p, hp, -, rfl⟩
    exact hp.length_lt_natCard.le)
  have hnon : lengths.Nonempty := by
    obtain ⟨a, b⟩ := e
    have hab := (SimpleGraph.mem_edgeSet _).mp he
    exact ⟨_, a, b, hab.toWalk, hab.isPath_toWalk, by simp, rfl⟩
  obtain ⟨n, ⟨u, v, p, hp, hep, rfl⟩, hmax⟩ := hfin.exists_maximal hnon
  have hle (x y : V) (q : H.Walk x y) (hq : q.IsPath) (heq : e ∈ q.edges) :
      q.length ≤ p.length := by
    have hqmem : q.length ∈ lengths := ⟨x, y, q, hq, heq, rfl⟩
    by_contra! h
    exact (hmax hqmem h.le).not_gt h
  refine ⟨u, v, p, hp, hep, unique_neighbor_of_maximal_path halt hp hep hle hc, ?_⟩
  simpa using unique_neighbor_of_maximal_path halt hp.reverse (by simpa using hep)
    (by simpa using hle) hc

-- A trail in an alternating graph alternates along its edge list.
private lemma chain_edges_of_alternating {H K : SimpleGraph V} {u v : V}
    (halt : H.IsAlternating K) (p : H.Walk u v) (hp : p.IsTrail) :
    p.edges.IsChain (fun a b => (a ∈ K.edgeSet) ≠ (b ∈ K.edgeSet)) := by
  induction p with
  | nil => simp
  | @cons u w v h q ih =>
    cases q with
    | nil => simp
    | @cons w x v h' r =>
      have hmem : s(u, w) ∉ (Walk.cons h' r).edges := hp.edges_nodup.notMem
      have hne : u ≠ x := fun heq ↦ hmem (by simp [Walk.edges_cons, heq, Sym2.eq_swap])
      refine List.IsChain.cons_cons ?_ (ih hp.of_cons)
      change (s(u, w) ∈ K.edgeSet) ≠ (s(w, x) ∈ K.edgeSet)
      rw [Sym2.eq_swap (a := u), SimpleGraph.mem_edgeSet, SimpleGraph.mem_edgeSet]
      exact prop_ne_iff_iff_not.mpr (halt hne h.symm h')

-- For a nonempty alternating list, the endpoint colors differ exactly when
-- its length is even.
private lemma even_length_iff_ends_differ {α : Type*} (P : α → Prop) (l : List α)
    (h : l.IsChain (fun a b ↦ P a ≠ P b)) {a b : α}
    (ha : l.head? = some a) (hb : l.getLast? = some b) :
    Even l.length ↔ P a ≠ P b := by
  induction l generalizing a with
  | nil => simp at ha
  | cons x xs ih =>
    have hxa : x = a := by simpa using ha
    subst a
    cases xs with
    | nil =>
      have hxb : x = b := by simpa using hb
      subst b
      simp
    | cons y ys =>
      obtain ⟨hxy, htail⟩ := List.isChain_cons_cons.mp h
      have hrec := ih htail (a := y) rfl (by simpa only [List.getLast?_cons_cons] using hb)
      rw [List.length_cons, Nat.even_add_one, hrec]
      simp only [ne_eq, propext_iff, not_not] at hxy ⊢
      tauto

private lemma head_edges_eq {u v : V} {p : G.Walk u v} (hp : ¬p.Nil) :
    p.edges.head? = some s(u, p.snd) := by
  rw [List.head?_eq_some_head (Walk.edges_eq_nil.not.mpr hp), Walk.head_edges_eq_mk_start_snd]

private lemma last_edges_eq {u v : V} {p : G.Walk u v} (hp : ¬p.Nil) :
    p.edges.getLast? = some s(p.penultimate, v) := by
  rw [List.getLast?_eq_some_getLast (Walk.edges_eq_nil.not.mpr hp),
    Walk.getLast_edges_eq_mk_penultimate_end]

private lemma even_chain_of_cycle {H K : SimpleGraph V} {u : V}
    (halt : H.IsAlternating K) (c : H.Walk u u) (hc : c.IsCycle) :
    Even c.length ∧
      (c.edges ++ c.edges.take 1).IsChain (fun a b => (a ∈ K.edgeSet) ≠ (b ∈ K.edgeSet)) := by
  have hchain := chain_edges_of_alternating halt c hc.isTrail
  have hends : (s(c.penultimate, u) ∈ K.edgeSet) ≠ (s(u, c.snd) ∈ K.edgeSet) := by
    rw [Sym2.eq_swap (a := c.penultimate), SimpleGraph.mem_edgeSet, SimpleGraph.mem_edgeSet]
    exact prop_ne_iff_iff_not.mpr (halt hc.snd_ne_penultimate.symm
      (Walk.adj_penultimate hc.not_nil).symm (Walk.adj_snd hc.not_nil))
  constructor
  · rw [← c.length_edges]
    exact (even_length_iff_ends_differ _ _ hchain (head_edges_eq hc.not_nil)
      (last_edges_eq hc.not_nil)).mpr hends.symm
  · rw [List.isChain_append, List.take_one, head_edges_eq hc.not_nil, last_edges_eq hc.not_nil]
    simpa using And.intro hchain hends

private lemma free_of_unique_diff_neighbor {M N : G.Subgraph} (hM : M.IsMatching)
    (hN : N.IsMatching) {x y : V} (hxy : N.Adj x y) (hnot : ¬M.Adj x y)
    (huniq : ∀ z, (M.spanningCoe ∆ N.spanningCoe).Adj x z → z = y) : x ∉ M.verts := by
  intro hx
  obtain ⟨z, hxz, _⟩ := hM hx
  have hnz : ¬N.Adj x z := fun hz ↦ hnot (hN.eq_of_adj_left hz hxy ▸ hxz)
  exact hnot (huniq z (matchingDiff_adj.mpr (Or.inl ⟨hxz, hnz⟩)) ▸ hxz)

private lemma no_augmenting_path [Finite V] {M : G.Subgraph} (hM : IsMaximumMatching G M)
    {u v : V} {p : G.Walk u v} (hp : p.IsPath) (hpos : 0 < p.length)
    (hu : u ∉ M.verts) (hv : v ∉ M.verts)
    (halt : p.edges.IsChain (fun a b => (a ∈ M.edgeSet) ≠ (b ∈ M.edgeSet))) : False := by
  have hne : u ≠ v := mt hp.nil_iff_eq.mpr (Walk.not_nil_iff_lt_length.mpr hpos)
  exact (MetaMathlibExt.berge_general G M hM.isMatching).mp hM.2
    ⟨u, v, hne, p, hp.support_nodup, hu, hv, halt, hpos⟩

private lemma chain_edges_reverse {S : Set (Sym2 V)} {u v : V} {p : G.Walk u v}
    (h : p.edges.IsChain (fun a b => (a ∈ S) ≠ (b ∈ S))) :
    p.reverse.edges.IsChain (fun a b => (a ∈ S) ≠ (b ∈ S)) := by
  rw [Walk.edges_reverse, List.isChain_reverse]
  exact h.imp (fun _ _ hne ↦ hne.symm)

private lemma alternating_witness_of_matchingDiff [Finite V] {M N : G.Subgraph}
    (hM : IsMaximumMatching G M) (hN : IsMaximumMatching G N) {e : Sym2 V}
    (he : e ∈ (M.spanningCoe ∆ N.spanningCoe).edgeSet) :
    (∃ (u v : V) (p : G.Walk u v),
      p.IsPath ∧ 0 < p.length ∧ Even p.length ∧ u ∉ M.verts ∧ e ∈ p.edges ∧
        p.edges.IsChain (fun a b => (a ∈ M.edgeSet) ≠ (b ∈ M.edgeSet))) ∨
    (∃ (u : V) (c : G.Walk u u),
      c.IsCycle ∧ Even c.length ∧ e ∈ c.edges ∧
        (c.edges ++ c.edges.take 1).IsChain (fun a b => (a ∈ M.edgeSet) ≠ (b ∈ M.edgeSet))) := by
  classical
  let H := M.spanningCoe ∆ N.spanningCoe
  have hle : H ≤ G := matchingDiff_le M N
  have halt : H.IsAlternating M.spanningCoe := matchingDiff_alternating hM.1 hN.1
  rcases exists_cycle_or_terminal_path halt he with ⟨u, c, hc, hce⟩ | ⟨u, v, p, hp, hpe, hu, hv⟩
  · obtain ⟨heven, hchain⟩ := even_chain_of_cycle halt c hc
    refine Or.inr ⟨u, c.mapLe hle, (Walk.isCycle_mapLe hle).2 hc, ?_, ?_, ?_⟩
    · simpa using heven
    · simpa only [Walk.edges_mapLe_eq_edges] using hce
    · simpa only [Walk.edges_mapLe_eq_edges, Subgraph.edgeSet_spanningCoe] using hchain
  · have hnil : ¬p.Nil := Walk.edges_eq_nil.not.mp (List.ne_nil_of_mem hpe)
    have hpos := Walk.not_nil_iff_lt_length.mp hnil
    have hchainM : p.edges.IsChain (fun a b => (a ∈ M.edgeSet) ≠ (b ∈ M.edgeSet)) := by
      simpa only [Subgraph.edgeSet_spanningCoe] using
        chain_edges_of_alternating halt p hp.isTrail
    have haltN : H.IsAlternating N.spanningCoe := by
      rw [show H = N.spanningCoe ∆ M.spanningCoe by exact symmDiff_comm _ _]
      exact matchingDiff_alternating hN.1 hM.1
    have hchainN : p.edges.IsChain (fun a b => (a ∈ N.edgeSet) ≠ (b ∈ N.edgeSet)) := by
      simpa only [Subgraph.edgeSet_spanningCoe] using
        chain_edges_of_alternating haltN p hp.isTrail
    have hu' := matchingDiff_adj.mp (Walk.adj_snd hnil)
    have hv' := matchingDiff_adj.mp (Walk.adj_penultimate hnil).symm
    have hpG := (Walk.isPath_mapLe hle).2 hp
    have hposG : 0 < (p.mapLe hle).length := by simpa using hpos
    have even_of_ends (hends : M.Adj u p.snd ≠ M.Adj v p.penultimate) : Even p.length := by
      rw [← p.length_edges]
      apply (even_length_iff_ends_differ _ _ hchainM (head_edges_eq hnil) (last_edges_eq hnil)).mpr
      rw [Sym2.eq_swap (a := p.penultimate), Subgraph.mem_edgeSet, Subgraph.mem_edgeSet]
      exact hends
    rcases hu' with ⟨huM, huN⟩ | ⟨huN, huM⟩ <;> rcases hv' with ⟨hvM, hvN⟩ | ⟨hvN, hvM⟩
    · have huN' := free_of_unique_diff_neighbor hN.1 hM.1 huM huN
        (by simpa [symmDiff_comm] using hu)
      have hvN' := free_of_unique_diff_neighbor hN.1 hM.1 hvM hvN
        (by simpa [symmDiff_comm] using hv)
      exact (no_augmenting_path hN hpG hposG huN' hvN'
        (by simpa only [Walk.edges_mapLe_eq_edges] using hchainN)).elim
    · have hvM' := free_of_unique_diff_neighbor hM.1 hN.1 hvN hvM hv
      have heven := even_of_ends (fun h ↦ hvM (h ▸ huM))
      refine Or.inl ⟨v, u, p.reverse.mapLe hle, (Walk.isPath_mapLe hle).2 hp.reverse,
        ?_, ?_, hvM', ?_, ?_⟩
      · simpa using hpos
      · simpa using heven
      · simpa only [Walk.edges_mapLe_eq_edges, Walk.edges_reverse, List.mem_reverse] using hpe
      · simpa only [Walk.edges_mapLe_eq_edges] using chain_edges_reverse hchainM
    · have huM' := free_of_unique_diff_neighbor hM.1 hN.1 huN huM hu
      have heven := even_of_ends (fun h ↦ huM (h ▸ hvM))
      exact Or.inl ⟨u, v, p.mapLe hle, hpG, hposG, by simpa using heven, huM',
        by simpa only [Walk.edges_mapLe_eq_edges] using hpe,
        by simpa only [Walk.edges_mapLe_eq_edges] using hchainM⟩
    · have huM' := free_of_unique_diff_neighbor hM.1 hN.1 huN huM hu
      have hvM' := free_of_unique_diff_neighbor hM.1 hN.1 hvN hvM hv
      exact (no_augmenting_path hM hpG hposG huM' hvM'
        (by simpa only [Walk.edges_mapLe_eq_edges] using hchainM)).elim

variable {M : G.Subgraph}

-- Pairing consecutive entries shows that an even alternating list is balanced.
-- Its endpoints also have opposite membership when the list is nonempty.
private theorem flip_even_alternating {α : Type*} (P : α → Prop) [DecidablePred P]
    (l : List α) (hlen : l.length % 2 = 0) (hchain : l.IsChain (fun a b => P a ≠ P b)) :
    l.countP (fun a => decide (P a)) = l.countP (fun a => decide (¬ P a)) ∧
      ∀ hne : l ≠ [], P (l.head hne) ↔ ¬ P (l.getLast hne) := by
  induction l using List.twoStepInduction with
  | nil => simp
  | singleton a => simp at hlen
  | cons_cons a b l ih _ =>
      have hlen' : l.length % 2 = 0 := by
        simp only [List.length_cons] at hlen
        omega
      obtain ⟨hcount, hends⟩ := ih hlen' hchain.tail.tail
      have hab := prop_ne_iff_iff_not.mp (List.isChain_cons_cons.mp hchain).1
      constructor
      · by_cases ha : P a
        · have hb : ¬ P b := hab.mp ha
          simp [ha, hb, hcount]
        · have hb : P b := by tauto
          simp [ha, hb, hcount]
      · intro hne
        cases l with
        | nil => exact hab
        | cons c l =>
            have hbc := prop_ne_iff_iff_not.mp (List.isChain_cons_cons.mp hchain.tail).1
            have hac : P a ↔ P c := by tauto
            simpa only [List.head_cons, List.getLast_cons_cons] using
              hac.trans (hends (List.cons_ne_nil _ _))

private theorem flip_ncard_list_filter {α : Type*} (l : List α)
    (P : α → Prop) [DecidablePred P] (hl : l.Nodup) :
    ({a | a ∈ l ∧ P a} : Set α).ncard = l.countP (fun a => decide (P a)) := by
  classical
  have heq : {a | a ∈ l ∧ P a} = ((l.filter (fun a => decide (P a))).toFinset : Set α) := by
    ext a
    simp [and_comm]
  rw [heq, Set.ncard_coe_finset, List.toFinset_card_of_nodup (List.filter_sublist.nodup hl),
    List.countP_eq_length_filter]

-- At each incident vertex, the walk has at most one off-matching edge. Moreover,
-- if the vertex is matched in M, at least one of the walk edges there is in M.
private def FlipLocal (M H : G.Subgraph) (x : V) : Prop :=
  (∀ ⦃y z⦄, y ≠ z → H.Adj x y → H.Adj x z → (M.Adj x y ↔ ¬ M.Adj x z)) ∧
    (x ∉ M.verts ∨ ∃ y, H.Adj x y ∧ M.Adj x y)

private theorem flip_local_of_pair {H : G.Subgraph} {x a b : V}
    (hN : H.neighborSet x = {a, b}) (hAB : M.Adj x a ↔ ¬ M.Adj x b) : FlipLocal M H x := by
  have hmem (y : V) : H.Adj x y ↔ y = a ∨ y = b := by
    rw [← Subgraph.mem_neighborSet, hN]
    simp
  refine ⟨?_, Or.inr ?_⟩
  · intro y z hyz hy hz
    rcases (hmem y).mp hy with rfl | rfl <;> rcases (hmem z).mp hz with rfl | rfl
    · exact (hyz rfl).elim
    · exact hAB
    · tauto
    · exact (hyz rfl).elim
  · by_cases ha : M.Adj x a
    · exact ⟨a, (hmem a).mpr (Or.inl rfl), ha⟩
    · exact ⟨b, (hmem b).mpr (Or.inr rfl), by tauto⟩

private theorem flip_local_of_singleton {H : G.Subgraph} {x a : V}
    (hN : H.neighborSet x = {a}) (hA : x ∉ M.verts ∨ M.Adj x a) : FlipLocal M H x := by
  have hmem (y : V) : H.Adj x y ↔ y = a := by
    rw [← Subgraph.mem_neighborSet, hN, Set.mem_singleton_iff]
  refine ⟨?_, hA.imp_right fun ha => ⟨a, (hmem a).mpr rfl, ha⟩⟩
  intro y z hyz hy hz
  exact (hyz (((hmem y).mp hy).trans ((hmem z).mp hz).symm)).elim

private theorem flip_local_at_internal {u v : V} {p : G.Walk u v} {i : ℕ}
    (hi : i ≠ 0) (hil : i < p.length)
    (hN : p.toSubgraph.neighborSet (p.getVert i) = {p.getVert (i - 1), p.getVert (i + 1)})
    (hchain : p.edges.IsChain (fun a b => (a ∈ M.edgeSet) ≠ (b ∈ M.edgeSet))) :
    FlipLocal M p.toSubgraph (p.getVert i) := by
  apply flip_local_of_pair hN
  have hi' : i - 1 + 1 = i := by omega
  have h := hchain.getElem (i - 1) (by simpa [hi'] using hil)
  simp only [Walk.getElem_edges, hi', Subgraph.mem_edgeSet] at h
  rw [M.adj_comm] at h
  exact prop_ne_iff_iff_not.mp h

private theorem flip_local_of_path {u v : V} {p : G.Walk u v} (hp : p.IsPath)
    (hpos : 0 < p.length) (heven : Even p.length) (hfree : u ∉ M.verts)
    (hchain : p.edges.IsChain (fun a b => (a ∈ M.edgeSet) ≠ (b ∈ M.edgeSet))) :
    ∀ x ∈ p.support, FlipLocal M p.toSubgraph x := by
  classical
  have hnil : ¬ p.Nil := Walk.not_nil_iff_lt_length.mpr hpos
  have hne := Walk.edges_eq_nil.not.mpr hnil
  have hlast : M.Adj v p.penultimate := by
    have h := (flip_even_alternating (· ∈ M.edgeSet) p.edges
      (by simpa only [Walk.length_edges] using Nat.even_iff.mp heven) hchain).2 hne
    rw [Walk.head_edges_eq_mk_start_snd, Walk.getLast_edges_eq_mk_penultimate_end,
      Subgraph.mem_edgeSet, Subgraph.mem_edgeSet] at h
    by_contra hlast
    exact hfree (h.mpr (fun hadj => hlast hadj.symm)).fst_mem
  intro x hx
  obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hx
  by_cases hi0 : i = 0
  · simpa only [hi0, Walk.getVert_zero] using
      flip_local_of_singleton (hp.neighborSet_toSubgraph_startpoint hnil) (Or.inl hfree)
  by_cases hiel : i = p.length
  · simpa only [hiel, Walk.getVert_length] using
      flip_local_of_singleton (hp.neighborSet_toSubgraph_endpoint hnil) (Or.inr hlast)
  exact flip_local_at_internal hi0 (by omega) (hp.neighborSet_toSubgraph_internal hi0 (by omega))
    hchain

private theorem flip_local_of_cycle {u : V} {c : G.Walk u u} (hc : c.IsCycle)
    (hchain : (c.edges ++ c.edges.take 1).IsChain (fun a b => (a ∈ M.edgeSet) ≠ (b ∈ M.edgeSet))) :
    ∀ x ∈ c.support, FlipLocal M c.toSubgraph x := by
  have hne := Walk.edges_eq_nil.not.mpr hc.not_nil
  have htake : c.edges.take 1 ≠ [] := by
    have hpos := hc.three_le_length
    rw [← List.length_pos_iff, List.length_take, Walk.length_edges]
    omega
  have hclose := hchain.rel_getLast_head_of_append hne htake
  have hfirst : (c.edges.take 1).head htake = c.edges.head hne := by
    simp only [List.head_eq_getElem, List.getElem_take]
  rw [hfirst, Walk.head_edges_eq_mk_start_snd, Walk.getLast_edges_eq_mk_penultimate_end,
    Subgraph.mem_edgeSet, Subgraph.mem_edgeSet] at hclose
  have hlast : M.Adj u c.penultimate ≠ M.Adj u c.snd := by
    rw [M.adj_comm]
    exact hclose
  have hstart : FlipLocal M c.toSubgraph u :=
    flip_local_of_pair hc.neighborSet_toSubgraph_endpoint (prop_ne_iff_iff_not.mp hlast.symm)
  intro x hx
  obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hx
  by_cases hi0 : i = 0
  · simpa only [hi0, Walk.getVert_zero] using hstart
  by_cases hiel : i = c.length
  · simpa only [hiel, Walk.getVert_length] using hstart
  exact flip_local_at_internal hi0 (by omega) (hc.neighborSet_toSubgraph_internal hi0 (by omega))
    hchain.left_of_append

-- Flip the edges of H, taking the subgraph on the support of the resulting graph
-- so that isolated vertices do not count as matched.
private theorem flip_isMatching {H : G.Subgraph} (hM : M.IsMatching)
    (hLocal : ∀ x ∈ H.verts, FlipLocal M H x) :
    ∃ N : G.Subgraph,
      N.IsMatching ∧ N.edgeSet = (M.edgeSet \ H.edgeSet) ∪ (H.edgeSet \ M.edgeSet) := by
  let F := (M.spanningCoe \ H.spanningCoe) ⊔ (H.spanningCoe \ M.spanningCoe)
  have hFG : F ≤ G := sup_le (sdiff_le.trans M.spanningCoe_le) (sdiff_le.trans H.spanningCoe_le)
  let N := (SimpleGraph.toSubgraph F hFG).induce F.support
  have hF (x y : V) : F.Adj x y ↔ (M.Adj x y ∧ ¬ H.Adj x y) ∨ (H.Adj x y ∧ ¬ M.Adj x y) :=
    Iff.rfl
  have hN (x y : V) : N.Adj x y ↔ F.Adj x y := by
    simp only [N, Subgraph.induce_adj, SimpleGraph.toSubgraph_adj]
    exact ⟨fun h => h.2.2, fun h => ⟨⟨y, h⟩, ⟨x, h.symm⟩, h⟩⟩
  refine ⟨N, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy⟩ : ∃ y, F.Adj x y := show x ∈ F.support from hx
    refine ⟨y, (hN x y).mpr hy, ?_⟩
    have cross {a b : V} (ha : M.Adj x a) (hna : ¬ H.Adj x a)
        (hb : H.Adj x b) : False := by
      rcases (hLocal x hb.fst_mem).2 with hf | ⟨z, hz, hzM⟩
      · exact hf ha.fst_mem
      · exact hna (hM.eq_of_adj_left hzM ha ▸ hz)
    intro z hz
    rcases (hF x y).mp hy with ⟨hyM, hyH⟩ | ⟨hyH, hyM⟩ <;>
      rcases (hF x z).mp ((hN x z).mp hz) with ⟨hzM, hzH⟩ | ⟨hzH, hzM⟩
    · exact hM.eq_of_adj_left hzM hyM
    · exact (cross hyM hyH hzH).elim
    · exact (cross hzM hzH hyH).elim
    · by_contra hzy
      exact hzM (((hLocal x hzH.fst_mem).1 hzy hzH hyH).mpr hyM)
  · have hspan : N.spanningCoe = F := by
      ext x y
      exact hN x y
    rw [← N.edgeSet_spanningCoe, hspan]
    simp only [F, SimpleGraph.edgeSet_sup, SimpleGraph.edgeSet_sdiff, Subgraph.edgeSet_spanningCoe]

private theorem exists_maximum_matching_flip [Finite V] {u v : V} {p : G.Walk u v}
    (hM : IsMaximumMatching G M) (hnodup : p.edges.Nodup) (heven : Even p.length)
    (hchain : p.edges.IsChain (fun a b => (a ∈ M.edgeSet) ≠ (b ∈ M.edgeSet)))
    (hLocal : ∀ x ∈ p.support, FlipLocal M p.toSubgraph x) :
    ∃ N : G.Subgraph, IsMaximumMatching G N ∧ ∀ e ∈ p.edges, (e ∈ N.edgeSet ↔ e ∉ M.edgeSet) := by
  classical
  obtain ⟨N, hN, hEdge⟩ := flip_isMatching hM.isMatching
    (fun x hx => hLocal x (p.mem_verts_toSubgraph.mp hx))
  have hs (e : Sym2 V) : e ∈ p.toSubgraph.edgeSet ↔ e ∈ p.edges := p.mem_edges_toSubgraph
  have hcount := (flip_even_alternating (· ∈ M.edgeSet) p.edges
    (by simpa only [Walk.length_edges] using Nat.even_iff.mp heven) hchain).1
  have hMN : M.edgeSet \ N.edgeSet = {e | e ∈ p.edges ∧ e ∈ M.edgeSet} := by
    ext e
    simp only [hEdge, Set.mem_sdiff, Set.mem_union, Set.mem_ofPred_eq, hs]
    tauto
  have hNM : N.edgeSet \ M.edgeSet = {e | e ∈ p.edges ∧ e ∉ M.edgeSet} := by
    ext e
    simp only [hEdge, Set.mem_sdiff, Set.mem_union, Set.mem_ofPred_eq, hs]
    tauto
  have hcard : N.edgeSet.ncard = M.edgeSet.ncard := by
    apply (Set.ncard_eq_ncard_iff_ncard_sdiff_eq_ncard_sdiff (Set.toFinite _) (Set.toFinite _)).mpr
    rw [hMN, hNM, flip_ncard_list_filter _ _ hnodup, flip_ncard_list_filter _ _ hnodup, hcount]
  refine ⟨N, ⟨hN, fun K hK => hcard ▸ hM.le_ncard hK⟩, ?_⟩
  intro e he
  simp [hEdge, he]

-- Keep the original edge hypothesis even though either side implies it.
set_option linter.unusedVariables false in
/-- **Berge's characterization of edges in some but not every maximum matching.**
Let `M` be a maximum matching of a finite simple graph `G`. An edge `e` of `G`
belongs to some but not every maximum matching if and only if it lies on a
positive even-length simple path starting at an `M`-free vertex, or on an
even-length simple cycle, with edges alternating in and out of `M` in either case.
No freeness assumption is imposed on the final vertex of the path: the first edge is
outside `M`, and the positive even length makes the last edge an edge of `M`. For a cycle,
appending the first edge checks alternation across the last and first edges as well.

Source: J.-C. Régin,
[A filtering algorithm for constraints of difference in CSPs](https://cdn.aaai.org/AAAI/1994/AAAI94-055.pdf),
AAAI-94, p. 364, Definition 6 and Property 1 (attributed to Berge).
-/
public theorem mem_some_but_not_all_maximum_matchings_iff {V : Type*} [Finite V]
    (G : SimpleGraph V) (M : G.Subgraph) (hM : IsMaximumMatching G M)
    (e : Sym2 V) (he : e ∈ G.edgeSet) :
    ((∃ N : G.Subgraph, IsMaximumMatching G N ∧ e ∈ N.edgeSet) ∧
      (∃ N : G.Subgraph, IsMaximumMatching G N ∧ e ∉ N.edgeSet)) ↔
    (∃ (u v : V) (p : G.Walk u v),
      p.IsPath ∧ 0 < p.length ∧ Even p.length ∧ u ∉ M.verts ∧ e ∈ p.edges ∧
        p.edges.IsChain (fun a b => (a ∈ M.edgeSet) ≠ (b ∈ M.edgeSet))) ∨
    (∃ (u : V) (c : G.Walk u u),
      c.IsCycle ∧ Even c.length ∧ e ∈ c.edges ∧
        (c.edges ++ c.edges.take 1).IsChain (fun a b => (a ∈ M.edgeSet) ≠ (b ∈ M.edgeSet))) := by
  constructor
  · rintro ⟨⟨N₁, hN₁, he₁⟩, ⟨N₂, hN₂, he₂⟩⟩
    have hdiff (N : G.Subgraph) :
        (M.spanningCoe ∆ N.spanningCoe).edgeSet =
          (M.edgeSet \ N.edgeSet) ∪ (N.edgeSet \ M.edgeSet) := by
      rw [symmDiff_def, SimpleGraph.edgeSet_sup, SimpleGraph.edgeSet_sdiff,
        SimpleGraph.edgeSet_sdiff, Subgraph.edgeSet_spanningCoe, Subgraph.edgeSet_spanningCoe]
    by_cases heM : e ∈ M.edgeSet
    · exact alternating_witness_of_matchingDiff hM hN₂ (hdiff N₂ ▸ Or.inl ⟨heM, he₂⟩)
    · exact alternating_witness_of_matchingDiff hM hN₁ (hdiff N₁ ▸ Or.inr ⟨he₁, heM⟩)
  · intro h
    have hex : ∃ N : G.Subgraph, IsMaximumMatching G N ∧ (e ∈ N.edgeSet ↔ e ∉ M.edgeSet) := by
      have ofWalk {u v : V} {p : G.Walk u v} (hep : e ∈ p.edges)
          (hh : ∃ N : G.Subgraph, IsMaximumMatching G N ∧
            ∀ f ∈ p.edges, (f ∈ N.edgeSet ↔ f ∉ M.edgeSet)) :
          ∃ N : G.Subgraph, IsMaximumMatching G N ∧ (e ∈ N.edgeSet ↔ e ∉ M.edgeSet) := by
        obtain ⟨N, hN, hflip⟩ := hh
        exact ⟨N, hN, hflip e hep⟩
      rcases h with ⟨u, v, p, hp, hpos, heven, hfree, hep, hchain⟩ | ⟨u, c, hc, heven, hec, hchain⟩
      · exact ofWalk hep (exists_maximum_matching_flip hM hp.isTrail.edges_nodup heven hchain
          (flip_local_of_path hp hpos heven hfree hchain))
      · exact ofWalk hec (exists_maximum_matching_flip hM hc.isTrail.edges_nodup heven
          hchain.left_of_append (flip_local_of_cycle hc hchain))
    obtain ⟨N, hN, hflip⟩ := hex
    by_cases heM : e ∈ M.edgeSet
    · exact ⟨⟨M, hM, heM⟩, ⟨N, hN, fun heN => hflip.mp heN heM⟩⟩
    · exact ⟨⟨N, hN, hflip.mpr heM⟩, ⟨M, hM, heM⟩⟩

/-- Let `M` be a maximum matching of a finite simple graph `G`. An edge `e` of `G` belongs to
some maximum matching if and only if it belongs to `M`, or lies on a positive even-length simple
path starting at an `M`-free vertex, or on an even-length simple cycle, with edges alternating in
and out of `M` in either case. This follows from the characterization of edges in some but not
every maximum matching.

Source: J.-C. Régin,
[A filtering algorithm for constraints of difference in CSPs](https://cdn.aaai.org/AAAI/1994/AAAI94-055.pdf),
AAAI-94, p. 364, Definition 6 and Property 1 (attributed to Berge); the general form here is
derived from Property 1, and Régin draws the same consequence right after it for matchings
covering one side of a bipartite graph.
-/
public theorem mem_some_maximum_matching_iff {V : Type*} [Finite V]
    (G : SimpleGraph V) (M : G.Subgraph) (hM : IsMaximumMatching G M)
    (e : Sym2 V) (he : e ∈ G.edgeSet) :
    (∃ N : G.Subgraph, IsMaximumMatching G N ∧ e ∈ N.edgeSet) ↔
      e ∈ M.edgeSet ∨
        (∃ (u v : V) (p : G.Walk u v),
          p.IsPath ∧ 0 < p.length ∧ Even p.length ∧ u ∉ M.verts ∧ e ∈ p.edges ∧
            p.edges.IsChain (fun a b => (a ∈ M.edgeSet) ≠ (b ∈ M.edgeSet))) ∨
        (∃ (u : V) (c : G.Walk u u),
          c.IsCycle ∧ Even c.length ∧ e ∈ c.edges ∧
            (c.edges ++ c.edges.take 1).IsChain
              (fun a b => (a ∈ M.edgeSet) ≠ (b ∈ M.edgeSet))) := by
  classical
  have h := mem_some_but_not_all_maximum_matchings_iff G M hM e he
  constructor
  · intro hex
    by_cases heM : e ∈ M.edgeSet
    · exact Or.inl heM
    · exact Or.inr (h.mp ⟨hex, ⟨M, hM, heM⟩⟩)
  · rintro (heM | hw)
    · exact ⟨M, hM, heM⟩
    · exact (h.mpr hw).1

end MathlibExt.Combinatorics.Matching
