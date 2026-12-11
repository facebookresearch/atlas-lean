/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Logic.Equiv.Option
import Mathlib.Tactic.Linarith

/-!
# Degree-sequence completion of vertex-deleted cards

Deleting a vertex lowers each of its neighbors by one degree. At a threshold $k$, precisely
the neighbors of card-degree $k$ cross that threshold. This recovers their number without
knowing their labels, and recovers the actual neighbors when each degree class is uniform.
-/

namespace SimpleGraph

open Finset

variable {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)

/-- **Matching vertex-deleted decks.** A bijection of vertex sets matches the decks if for
each vertex the induced graph on its complement is isomorphic to the card at the corresponding
vertex. The card isomorphisms need not be restrictions of the bijection, or agree on overlaps.

Source: C. Groenland et al., *Reconstructing the degree sequence of a sparse graph from a
partial deck*, [§1, pp. 1–2](https://people.maths.ox.ac.uk/scott/Papers/reconpartial.pdf#page=1),
for the multiset of unlabeled cards. Here equal multiplicities are witnessed by a bijection. -/
@[expose] public def MatchesVertexDeck (e : V ≃ W) : Prop :=
  ∀ v, Nonempty (G.induce {v}ᶜ ≃g H.induce {e v}ᶜ)

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
variable [Fintype W] [DecidableEq W] [DecidableRel H.Adj]

private abbrev Rest (v : V) := (↑({v}ᶜ : Set V))
private abbrev cardAt (v : V) := G.induce ({v}ᶜ : Set V)

private lemma card_edges (v : V) :
    (cardAt G v).edgeFinset.card + G.degree v = G.edgeFinset.card := by
  change (G.induce {v}ᶜ).edgeFinset.card + _ = _
  rw [card_edgeFinset_induce_compl_singleton, card_edgeFinset_deleteIncidenceSet]
  apply Nat.sub_add_cancel; rw [← card_incidenceFinset_eq_degree]
  exact card_le_card (G.incidenceFinset_subset v)

omit [DecidableEq V] [DecidableEq W] in
/-- **The deck matching preserves edge count and deleted degree.** For finite simple graphs
on at least three vertices, a bijection matching their vertex-deleted cards preserves the
number of edges and pairs each deleted vertex with one of the same original degree.

Source: C. Groenland et al., *Reconstructing the degree sequence of a sparse graph from a
partial deck*, [§1, p. 2](https://people.maths.ox.ac.uk/scott/Papers/reconpartial.pdf#page=2),
for the full-deck edge count and the consequent degree recovery. -/
public theorem MatchesVertexDeck.edges_degrees {e : V ≃ W} (matchCards : G.MatchesVertexDeck H e)
    (order : 3 ≤ Fintype.card V) : G.edgeFinset.card = H.edgeFinset.card ∧
      ∀ v, G.degree v = H.degree (e v) := by
  classical
  have cardEq (v) := (matchCards v).some.card_edgeFinset_eq
  have sumG := sum_congr (s₁ := (univ : Finset V)) rfl (fun v _ => card_edges G v)
  have sumH := sum_congr (s₁ := (univ : Finset V)) rfl (fun v _ => card_edges H (e v))
  simp only [sum_add_distrib, sum_const, card_univ, smul_eq_mul] at sumG sumH
  simp_rw [cardEq] at sumG
  have total : (∑ v, H.degree (e v)) = ∑ w, H.degree w := e.sum_comp (fun w => H.degree w)
  rw [total, H.sum_degrees_eq_twice_card_edges] at sumH
  simp only [cardAt] at sumH
  rw [G.sum_degrees_eq_twice_card_edges] at sumG
  have same : G.edgeFinset.card = H.edgeFinset.card := by
    by_contra! ne; rcases ne.lt_or_gt with h | h <;> nlinarith
  exact ⟨same, fun v => by have := card_edges G v; have := card_edges H (e v); grind⟩

private lemma card_degree (v : V) (u : Rest v) :
    (cardAt G v).degree u + (if G.Adj v u then 1 else 0) = G.degree u := by
  have map := map_neighborFinset_induce (G := G) (s := ({v}ᶜ : Set V)) u
  have erase : G.neighborFinset u ∩ ({v}ᶜ : Set V).toFinset = (G.neighborFinset u).erase v := by
    ext x; simp [and_comm]
  have size := congrArg Finset.card map
  rw [card_map, card_neighborFinset_eq_degree, erase] at size
  change (cardAt G v).degree u = _ at size
  by_cases adj : G.Adj v u
  · rw [ite_eq_left adj, size, card_erase_add_one ((G.mem_neighborFinset _ _).mpr adj.symm),
      card_neighborFinset_eq_degree]
  · have absent : v ∉ G.neighborFinset u := fun hv => adj ((G.mem_neighborFinset _ _).mp hv).symm
    rw [ite_eq_right adj, size, erase_eq_of_notMem absent,
      add_zero, card_neighborFinset_eq_degree]

/-- **Degree-sequence-completable card.** The card obtained by deleting $v$ from a finite
simple graph is degree-sequence-completable if each degree class *in that card* is either
entirely adjacent to $v$ in the original graph or entirely nonadjacent to it.

Source: A. M. Steane, *Graph reconstruction and generation from one card and the degree
sequence*, [definition on p. 3](https://arxiv.org/pdf/1810.02602#page=3). -/
@[expose] public def IsDegreeCompletable (v : V) : Prop :=
  ∀ u w : ({v}ᶜ : Set V), (G.induce {v}ᶜ).degree u = (G.induce {v}ᶜ).degree w →
    (G.Adj v u ↔ G.Adj v w)

/-- **Mulla's criterion for completing a deleted card.** A card at $v$ of a finite simple
graph is degree-sequence-completable exactly when no neighbor of $v$ has original degree
one greater than a nonneighbor other than $v$ itself.

Source: A. M. Steane, *Graph reconstruction and generation from one card and the degree
sequence*, [Theorem 3, pp. 5–6](https://arxiv.org/pdf/1810.02602#page=5), credited there to
F. S. Mulla (1978). -/
public theorem degreeCompletable_iff (v : V) : G.IsDegreeCompletable v ↔
    ∀ u w, G.Adj v u → w ≠ v → ¬G.Adj v w → G.degree u ≠ G.degree w + 1 := by
  constructor
  · intro pure u w adj ne notAdj eq
    let i : Rest v := ⟨u, adj.ne.symm⟩; let j : Rest v := ⟨w, ne⟩
    have hi := card_degree G v i; have hj := card_degree G v j
    simp only [i, j, adj, notAdj, ↓reduceIte, add_zero] at hi hj
    have same : (cardAt G v).degree i = (cardAt G v).degree j := by dsimp only [i, j]; omega
    exact notAdj ((pure i j same).mp adj)
  · intro no i j eq
    have hi := card_degree G v i; have hj := card_degree G v j
    change (cardAt G v).degree i = (cardAt G v).degree j at eq
    constructor
    · intro a; by_contra b
      simp only [a, b, ↓reduceIte] at hi hj
      exact no _ _ a j.prop b (by omega)
    · intro b; by_contra a
      simp only [a, b, ↓reduceIte] at hi hj
      exact no _ _ b i.prop a (by omega)

/-- **Steane's criterion for every card to be degree-sequence-completable.** All cards of a
finite simple graph are degree-sequence-completable if and only if no two original degrees
differ by one. In particular, regular graphs satisfy the criterion.

Source: A. M. Steane, *Graph reconstruction and generation from one card and the degree
sequence*, [Theorem 5, p. 7](https://arxiv.org/pdf/1810.02602#page=7). -/
public theorem all_degreeCompletable_iff : (∀ v, G.IsDegreeCompletable v) ↔
    ∀ u w, G.degree u ≠ G.degree w + 1 := by
  constructor
  · intro all u w eq
    have sizes : ((G.neighborFinset w).erase u).card < ((G.neighborFinset u).erase w).card := by
      by_cases edge : G.Adj u w
      · have hu := card_erase_add_one ((G.mem_neighborFinset u w).mpr edge)
        have hw := card_erase_add_one ((G.mem_neighborFinset w u).mpr edge.symm)
        simp only [card_neighborFinset_eq_degree] at hu hw; omega
      · have hu : w ∉ G.neighborFinset u := fun h => edge ((G.mem_neighborFinset _ _).mp h)
        have hw : u ∉ G.neighborFinset w := fun h => edge ((G.mem_neighborFinset _ _).mp h).symm
        simp [erase_eq_of_notMem hu, erase_eq_of_notMem hw, eq]
    obtain ⟨v, hv, miss⟩ := not_subset.mp (fun sub => sizes.not_ge (card_le_card sub))
    have ⟨vw, vu⟩ := mem_erase.mp hv
    have adj := (G.mem_neighborFinset u v).mp vu
    have notAdj : ¬G.Adj v w := fun e =>
      miss (mem_erase.mpr ⟨adj.ne.symm, (G.mem_neighborFinset _ _).mpr e.symm⟩)
    exact (degreeCompletable_iff G v).mp (all v) u w adj.symm vw.symm notAdj eq
  · exact fun no v => (degreeCompletable_iff G v).mpr (fun u w _ _ _ => no u w)


private abbrev freq {T : Type*} [Fintype T] (p : T → Prop) [DecidablePred p] := (univ.filter p).card

private lemma freq_equiv {T U : Type*} [Fintype T] [Fintype U] (e : T ≃ U)
    (p : T → Prop) (q : U → Prop) [DecidablePred p] [DecidablePred q] (eq : ∀ t, p t ↔ q (e t)) :
    freq p = freq q := by
  classical
  have h := e.sum_comp (fun u => if q u then 1 else (0 : ℕ))
  simp_rw [← eq] at h; simpa only [sum_boole, Nat.cast_id] using h

private noncomputable abbrev added {T : Type*} [Fintype T] [DecidableEq T]
    (d : T → ℕ) (N : Finset T) := univ.val.map (fun t => d t + if t ∈ N then 1 else 0)

-- Cumulative degree histograms avoid any recurrence or subtraction below degree zero.
private lemma crossing {T : Type*} [Fintype T] [DecidableEq T] (d : T → ℕ) (N : Finset T) (k : ℕ) :
    (added d N).countP (· ≤ k) + (N.filter (fun t => d t = k)).card = freq (fun t => d t ≤ k) := by
  rw [Multiset.countP_map, ← filter_val]
  change _ + _ = (univ.filter _).card
  rw [show N.filter (fun t => d t = k) = univ.filter (fun t => t ∈ N ∧ d t = k) by ext; simp]
  have id (t : T) : (if d t + (if t ∈ N then 1 else 0) ≤ k then 1 else 0) +
      (if t ∈ N ∧ d t = k then 1 else 0) = (if d t ≤ k then 1 else (0 : ℕ)) := by
    by_cases hm : t ∈ N <;> simp only [hm, ↓reduceIte, true_and, false_and] <;> split_ifs <;> omega
  have h := sum_congr (s₁ := univ) rfl (fun t _ => id t)
  simpa only [sum_add_distrib, sum_boole, Nat.cast_id, ← Finset.card_def] using h

private lemma histogram_ext {s t : Multiset ℕ} (h : ∀ k, s.countP (· ≤ k) = t.countP (· ≤ k)) :
    s = t := by
  have succ (s : Multiset ℕ) (k : ℕ) :
      s.countP (· ≤ k + 1) = s.countP (· ≤ k) + s.count (k + 1) := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons x s ih =>
      simp only [Multiset.countP_cons, Multiset.count_cons, ih]; split_ifs <;> omega
  apply Multiset.ext.mpr; intro k
  cases k with
  | zero => simpa only [Nat.le_zero, Multiset.count, eq_comm] using h 0
  | succ k => have h' := h (k + 1); rw [succ, succ, h k] at h'; omega

private lemma added_eq {T : Type*} [Fintype T] [DecidableEq T] (d : T → ℕ) (N M : Finset T) :
    added d N = added d M ↔ ∀ k, (N.filter (d · = k)).card = (M.filter (d · = k)).card := by
  constructor
  · intro eq k; have h := crossing d N k; rw [eq] at h; have := crossing d M k; omega
  · intro eq; apply histogram_ext; intro k
    have h := crossing d N k; rw [eq k] at h; have := crossing d M k; omega

private abbrev former (v : V) : Finset (Rest v) := univ.filter (fun u => G.Adj v u)

private lemma survivor (v : V) : added ((cardAt G v).degree ·) (former G v) =
    univ.val.map (fun u : Rest v => G.degree u) := by
  apply Multiset.map_congr rfl; intro u _; simpa [former] using card_degree G v u

/-- **Number of former neighbors in each card-degree class.** In a finite simple graph,
fix a deleted vertex $v$ and an integer $k\ge0$. Among surviving vertices, count those of
degree at most $k$ first in the card and then in the original graph. The first count exceeds
the second by exactly the number of former neighbors of $v$ whose card-degree is $k$.

Source: A. M. Steane, *Graph reconstruction and generation from one card and the degree
sequence*, [degree-list recovery procedure, pp. 3–4](https://arxiv.org/pdf/1810.02602#page=3).
The cumulative-count form is derived here. -/
public theorem card_degree_threshold (v : V) (k : ℕ) :
    (univ.filter (fun u : ({v}ᶜ : Set V) => G.degree u ≤ k)).card +
      (univ.filter (fun u : ({v}ᶜ : Set V) => G.Adj v u ∧ (G.induce {v}ᶜ).degree u = k)).card =
      (univ.filter (fun u : ({v}ᶜ : Set V) => (G.induce {v}ᶜ).degree u ≤ k)).card := by
  have h := crossing ((cardAt G v).degree ·) (former G v) k
  rw [survivor, Multiset.countP_map, ← filter_val] at h
  simpa only [former, filter_filter, ← Finset.card_def, freq, cardAt] using h

omit [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] [DecidableRel G.Adj]
  [DecidableRel H.Adj] in
private lemma lift_card {v : V} {w : W} (c : cardAt G v ≃g cardAt H w)
    (agree : ∀ u : Rest v, G.Adj v u ↔ H.Adj w (c u)) :
    ∃ p : G ≃g H, p v = w ∧ ∀ u : Rest v, p u = c u := by
  classical
  let g := ((Equiv.optionSubtype v).symm (Equiv.refl {x : V // x ≠ v})).val
  let h := ((Equiv.optionSubtype w).symm c.toEquiv).val
  let e := g.symm.trans h
  have eval (x) : e (g x) = h x := congrArg h (g.symm_apply_apply x)
  refine ⟨{ e with map_rel_iff' := ?_ }, eval none, fun u => eval (some u)⟩
  intro a b; obtain ⟨a, rfl⟩ := g.surjective a; obtain ⟨b, rfl⟩ := g.surjective b
  simp only [eval]; cases a <;> cases b
  · simp
  · exact (agree _).symm
  · rw [H.adj_comm, G.adj_comm]; exact (agree _).symm
  · exact c.map_rel_iff

omit [DecidableEq W] in
private lemma agree_of_degree_matching (v : V) (w : W) (c : cardAt G v ≃g cardAt H w)
    (r : Rest v ≃ Rest w) (degrees : ∀ i : Rest v, G.degree i = H.degree (r i))
    (pure : G.IsDegreeCompletable v) (u : Rest v) : G.Adj v u ↔ H.Adj w (c u) := by
  classical
  let k := (cardAt G v).degree u
  let d (i : Rest v) := (cardAt G v).degree i
  let T := univ.filter (fun i : Rest v => d i = k)
  let N := T.filter (fun i : Rest v => G.Adj v i)
  let M := T.filter (fun i : Rest v => H.Adj w (c i))
  have cardDeg (i : Rest v) : (cardAt H w).degree (c i) = d i := c.degree_eq i
  have cardOld := freq_equiv r (fun i : Rest v => G.degree i ≤ k) (fun j : Rest w => H.degree j ≤ k)
    (fun i => by rw [degrees])
  have cardNew := freq_equiv c.toEquiv (fun i : Rest v => d i ≤ k)
    (fun j : Rest w => (cardAt H w).degree j ≤ k)
    (fun i => by change _ ↔ (cardAt H w).degree (c i) ≤ k; rw [cardDeg])
  have cardM := freq_equiv c.toEquiv (fun i : Rest v => H.Adj w (c i) ∧ d i = k)
    (fun j : Rest w => H.Adj w j ∧ (cardAt H w).degree j = k)
    (fun i => by change _ ↔ H.Adj w (c i) ∧ (cardAt H w).degree (c i) = k; rw [cardDeg])
  have same : N.card = M.card := by
    have a := card_degree_threshold G v k; have b := card_degree_threshold H w k
    change freq _ + freq _ = freq _ at a b
    rw [← cardOld, ← cardNew, ← cardM] at b
    have e' := Nat.add_left_cancel (a.trans b.symm)
    have nl : N = univ.filter (fun i : Rest v => G.Adj v i ∧ d i = k) := by
      ext i; simp only [N, T, mem_filter, mem_univ, true_and]; exact and_comm
    have ml : M = univ.filter (fun i : Rest v => H.Adj w (c i) ∧ d i = k) := by
      ext i; simp only [M, T, mem_filter, mem_univ, true_and]; exact and_comm
    rw [nl, ml]; exact e'
  have subN : N ⊆ T := filter_subset ..; have subM : M ⊆ T := filter_subset ..
  have hu : u ∈ T := mem_filter.mpr ⟨mem_univ _, rfl⟩
  by_cases adj : G.Adj v u
  · have full : N = T := filter_eq_self.mpr (fun i hi => (pure i u (mem_filter.mp hi).2).mpr adj)
    have other := eq_of_subset_of_card_le subM (full ▸ same.le)
    exact iff_of_true adj (mem_filter.mp (other ▸ hu : u ∈ M)).2
  · have empty : N = ∅ := filter_eq_empty_iff.mpr
        (fun i hi hit => adj ((pure i u (mem_filter.mp hi).2).mp hit))
    have other : M = ∅ := card_eq_zero.mp (by rw [← same, empty]; rfl)
    apply iff_of_false adj; intro hit
    have h : u ∈ M := mem_filter.mpr ⟨hu, hit⟩
    simp [other] at h


omit [DecidableEq V] [DecidableEq W] in
private lemma degree_equiv
    (seq : univ.val.map (G.degree ·) = univ.val.map (H.degree ·)) :
    ∃ e : V ≃ W, ∀ v, G.degree v = H.degree (e v) := by
  classical
  have size (k : ℕ) := congrArg (Multiset.count k) seq
  have fibers (k : ℕ) :
      Fintype.card {v // G.degree v = k} = Fintype.card {w // H.degree w = k} := by
    simpa [Multiset.count_map, ← filter_val, Fintype.card_subtype, ← Finset.card_def, eq_comm]
      using size k
  let p k := Fintype.equivOfCardEq (fibers k)
  exact ⟨Equiv.ofFiberEquiv p, fun v => (Equiv.ofFiberEquiv_map p v).symm⟩

omit [DecidableEq W] in
/-- **One card and the original degree sequence determine a completable graph.** Suppose
two finite simple graphs have the same degree multiset and isomorphic cards at specified
vertices. If the card of the first graph is degree-sequence-completable, then the graphs
are isomorphic by an isomorphism extending the specified card isomorphism and matching
the deleted vertices. No lower bound on the order and no other cards are needed.

Source: A. M. Steane, *Graph reconstruction and generation from one card and the degree
sequence*, [pp. 3–4](https://arxiv.org/pdf/1810.02602#page=3), for reconstruction by
identifying the missing neighborhood on a degree-sequence-completable card. -/
public theorem exists_iso_extending_card_of_degree_multiset (v : V) (w : W)
    (c : G.induce {v}ᶜ ≃g H.induce {w}ᶜ)
    (seq : univ.val.map (G.degree ·) = univ.val.map (H.degree ·)) (pure : G.IsDegreeCompletable v) :
    ∃ p : G ≃g H, p v = w ∧ ∀ u : ({v}ᶜ : Set V), p u = c u := by
  classical
  obtain ⟨e, degrees⟩ := degree_equiv G H seq
  have sum : ∑ i, G.degree i = ∑ j, H.degree j := by
    simp_rw [degrees]; exact e.sum_comp (fun j => H.degree j)
  rw [G.sum_degrees_eq_twice_card_edges, H.sum_degrees_eq_twice_card_edges] at sum
  have cv : (cardAt G v).edgeFinset.card = (cardAt H w).edgeFinset.card := c.card_edgeFinset_eq
  have root : H.degree (e v) = H.degree w := by
    have := card_edges G v; have := card_edges H w; rw [← degrees]; omega
  let f := e.trans (Equiv.swap (e v) w)
  have fv : f v = w := by simp [f]
  let r : Rest v ≃ Rest w := f.subtypeEquiv (fun i => by change i ≠ v ↔ f i ≠ w; rw [← fv]; simp)
  have same (i : Rest v) : G.degree i = H.degree (r i) :=
    (degrees i).trans ((Equiv.apply_swap_eq_self (v := fun j => H.degree j) root (e i)).symm)
  exact lift_card G H c (agree_of_degree_matching G H v w c r same pure)

omit [Fintype W] [DecidableEq W] [DecidableRel H.Adj] in
/-- **A degree-sequence-completable card reconstructs the graph.** Suppose two finite
simple graphs of order at least three have matching vertex-deleted decks. If even one card
of the first graph is degree-sequence-completable, then the graphs are isomorphic. The
bijection matching the cards need not itself be a graph isomorphism.

Source: A. M. Steane, *Graph reconstruction and generation from one card and the degree
sequence*, [definition and reconstruction argument, pp. 3–4](https://arxiv.org/pdf/1810.02602#page=3).
This uses complete decks; it does not assert reconstruction for arbitrary graphs. -/
public theorem MatchesVertexDeck.iso_of_degreeCompletable {e : V ≃ W}
    (matchCards : G.MatchesVertexDeck H e) (order : 3 ≤ Fintype.card V) (v : V)
    (pure : G.IsDegreeCompletable v) : Nonempty (G ≃g H) := by
  classical
  let _ := Fintype.ofEquiv V e
  obtain ⟨_, degrees⟩ := MatchesVertexDeck.edges_degrees G H matchCards order
  have seq : univ.val.map (G.degree ·) = univ.val.map (H.degree ·) := by
    rw [← Multiset.map_univ_val_equiv e, Multiset.map_map]
    exact Multiset.map_congr rfl (fun i _ => degrees i)
  obtain ⟨p, _⟩ := exists_iso_extending_card_of_degree_multiset G H v (e v) (matchCards v).some
    seq pure
  exact ⟨p⟩

private lemma count_patterns {T : Type*} [Fintype T] [DecidableEq T] (d : T → ℕ) (N : Finset T) :
    (univ.filter (fun S : Finset T => added d S = added d N)).card =
      ∏ k ∈ univ.image d, (freq (fun t => d t = k)).choose ((N.filter (d · = k)).card) := by
  classical
  let keys := univ.image d
  let cls (k : ℕ) := univ.filter (d · = k)
  let quota (k : ℕ) := (N.filter (d · = k)).card
  let parts (k : keys) := (cls k.val).powersetCard (quota k.val)
  let candidates := univ.filter (fun S : Finset T => added d S = added d N)
  let slice (s : candidates) (k : keys) : parts k := ⟨s.val.filter (d · = k.val), by
    apply mem_powersetCard.mpr
    refine ⟨fun t ht => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ht).2⟩, ?_⟩
    exact (added_eq d s.val N).mp (mem_filter.mp s.prop).2 k.val⟩
  let merge (f : ∀ k : keys, parts k) := univ.biUnion (fun k => (f k).val)
  have inside (f : ∀ k : keys, parts k) (k : keys) {t : T} (ht : t ∈ (f k).val) : d t = k.val :=
    (mem_filter.mp ((mem_powersetCard.mp (f k).prop).1 ht)).2
  have recover (f : ∀ k : keys, parts k) (k : keys) :
      (merge f).filter (d · = k.val) = (f k).val := by
    ext t; constructor
    · intro h; obtain ⟨j, _, ht⟩ := mem_biUnion.mp (mem_filter.mp h).1
      have eq : j = k := Subtype.ext ((inside f j ht).symm.trans (mem_filter.mp h).2)
      rwa [← eq]
    · intro h; exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨k, mem_univ _, h⟩, inside f k h⟩
  have valid (f : ∀ k : keys, parts k) : merge f ∈ candidates := by
    apply mem_filter.mpr; refine ⟨mem_univ _, (added_eq ..).mpr (fun k => ?_)⟩
    by_cases hk : k ∈ keys
    · rw [recover f ⟨k, hk⟩]; exact (mem_powersetCard.mp (f ⟨k, hk⟩).prop).2
    · have absent (t : T) : d t ≠ k := fun eq => hk (eq ▸ mem_image_of_mem d (mem_univ t))
      simp [absent]
  let eq : candidates ≃ (∀ k : keys, parts k) := {
    toFun := slice, invFun := fun f => ⟨merge f, valid f⟩
    left_inv := by
      intro s; apply Subtype.ext; ext t; constructor
      · intro h; obtain ⟨k, _, ht⟩ := mem_biUnion.mp h; exact (mem_filter.mp ht).1
      · intro ht; exact mem_biUnion.mpr ⟨⟨d t, mem_image_of_mem d (mem_univ t)⟩, mem_univ _,
          mem_filter.mpr ⟨ht, rfl⟩⟩
    right_inv := fun f => funext (fun k => Subtype.ext (recover f k)) }
  have card := Fintype.card_congr eq
  simp only [Fintype.card_coe, Fintype.card_pi, parts, card_powersetCard] at card
  exact card.trans (prod_coe_sort keys (fun k => (cls k).card.choose (quota k)))

/-- **Candidate neighborhoods on a fixed labeled card.** Choose which surviving vertices
will be adjacent to the deleted vertex. Keep a choice exactly when increasing the chosen
card-degrees by one recovers the original multiset of degrees on the surviving vertices.

Source: A. M. Steane, *Graph reconstruction and generation from one card and the degree
sequence*, [pp. 3–4](https://arxiv.org/pdf/1810.02602#page=3), for the degree-sequence
completion problem. The finite set of labeled choices is defined here. -/
@[expose] public def degreeCompletionSets (v : V) : Finset (Finset ({v}ᶜ : Set V)) :=
  univ.filter (fun S => univ.val.map (fun u : ({v}ᶜ : Set V) =>
    (G.induce {v}ᶜ).degree u + if u ∈ S then 1 else 0) =
      univ.val.map (fun u : ({v}ᶜ : Set V) => G.degree u))

/-- **Exact number of labeled neighbor sets compatible with a vertex-deleted card.** Keep
the card and the degree multiset of the surviving vertices in the original finite simple
graph. If $m_k$ vertices in the card have degree $k$ and $r_k$ of them were neighbors of the
deleted vertex, there are $\prod_k\binom{m_k}{r_k}$ compatible choices. This counts subsets
of the fixed card, not isomorphism classes of completed graphs.

Source: A. M. Steane, *Graph reconstruction and generation from one card and the degree
sequence*, [pp. 3–4](https://arxiv.org/pdf/1810.02602#page=3), for recovery of the neighbor
counts by degree class. The labeled product formula is not stated there and is proved here. -/
public theorem card_degree_completion_count (v : V) :
    let d := fun u : ({v}ᶜ : Set V) => (G.induce {v}ᶜ).degree u
    (G.degreeCompletionSets v).card =
      ∏ k ∈ univ.image d, (univ.filter (d · = k)).card.choose
        (univ.filter (fun u : ({v}ᶜ : Set V) => G.Adj v u ∧ d u = k)).card := by
  classical
  have h := count_patterns ((cardAt G v).degree ·) (former G v)
  simp_rw [survivor] at h
  simpa only [degreeCompletionSets, freq, former, filter_filter, added, cardAt] using h

/-- **A unique labeled completion is equivalent to a uniform neighborhood in each degree class.**
In a finite simple graph, the degree sequence and a fixed card permit exactly one labeled
neighbor set if and only if that card is degree-sequence-completable. This uniqueness refers
to the fixed vertex labels, not to reconstruction up to graph isomorphism.

Source: A. M. Steane, *Graph reconstruction and generation from one card and the degree
sequence*, [pp. 3–4](https://arxiv.org/pdf/1810.02602#page=3), for the all-or-none rule
within each degree class. The cardinality equivalence follows here from the product formula. -/
public theorem card_degreeCompletionSets_eq_one_iff (v : V) :
    (G.degreeCompletionSets v).card = 1 ↔ G.IsDegreeCompletable v := by
  let d (i : Rest v) := (cardAt G v).degree i
  let A (k : ℕ) := univ.filter (fun i : Rest v => d i = k)
  let B (k : ℕ) := (A k).filter (fun i : Rest v => G.Adj v i)
  have size : (G.degreeCompletionSets v).card =
      ∏ k ∈ univ.image d, (A k).card.choose (B k).card := by
    rw [card_degree_completion_count]; apply prod_congr rfl; intro k _
    have eq : B k = univ.filter (fun i : Rest v => G.Adj v i ∧ d i = k) := by
      ext i; simp only [B, A, mem_filter, mem_univ, true_and]; exact and_comm
    rw [eq]
  rw [size, Finset.prod_eq_one_iff]; simp only [Nat.choose_eq_one_iff]
  constructor
  · intro all i j eq
    have hi : i ∈ A (d i) := mem_filter.mpr ⟨mem_univ _, rfl⟩
    have hj : j ∈ A (d i) := mem_filter.mpr ⟨mem_univ _, eq.symm⟩
    rcases all (d i) (mem_image_of_mem d (mem_univ i)) with empty | full
    · have no := filter_eq_empty_iff.mp (card_eq_zero.mp empty)
      exact iff_of_false (no hi) (no hj)
    · have yes := (Finset.card_filter_eq_iff.mp full.symm)
      exact iff_of_true (yes _ hi) (yes _ hj)
  · intro pure k hk
    obtain ⟨j, _, rfl⟩ := mem_image.mp hk
    by_cases pos : G.Adj v j
    · right; symm
      exact Finset.card_filter_eq_iff.mpr (fun i hi => (pure i j (mem_filter.mp hi).2).mpr pos)
    · left; apply card_eq_zero.mpr; apply filter_eq_empty_iff.mpr
      exact fun i hi hit => pos ((pure i j (mem_filter.mp hi).2).mp hit)

end SimpleGraph
