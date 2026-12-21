/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Data.Finset.Card

/-!
# Forcing sets of perfect matchings

In a finite graph, specifying some matching edges forces the remaining edges precisely when it
blocks every alternating cycle. At the largest possible forcing number, every pair of matching edges
already supports an alternating cycle on its endpoints.
-/

namespace SimpleGraph.Subgraph

open Finset
open scoped symmDiff

variable {V : Type*} {G : SimpleGraph V} {M N : G.Subgraph}

/-- **Forcing set for a perfect matching.** The specified edges belong to $M$, and no other
perfect matching of the ambient graph contains them all. Use this predicate with a proof that
$M$ is a perfect matching.

Source: Q. Liu and H. Zhang, *Maximizing the Minimum and Maximum Forcing Numbers of Perfect
Matchings of Graphs*, [§1, p. 2](https://arxiv.org/pdf/2011.10172#page=2). -/
@[expose] public def IsForcingSet (M : G.Subgraph) (S : Set (Sym2 V)) : Prop :=
  S ⊆ M.edgeSet ∧ ∀ N : G.Subgraph, N.IsPerfectMatching → S ⊆ N.edgeSet → N = M

private lemma diff_le : M.spanningCoe ∆ N.spanningCoe ≤ G :=
  symmDiff_le_sup.trans (sup_le M.spanningCoe_le N.spanningCoe_le)

private lemma different [Finite V] (hm : M.IsPerfectMatching) (hn : N.IsPerfectMatching)
    (ne : N ≠ M) : ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧
      p.toSubgraph.spanningCoe.IsAlternating M.spanningCoe ∧
      ∀ e ∈ p.edges, e ∉ M.edgeSet ∩ N.edgeSet := by
  classical
  -- A nontrivial component of the symmetric difference is an entire alternating cycle.
  let D := M.spanningCoe ∆ N.spanningCoe
  have ex : ∃ x y, D.Adj x y := by
    by_contra! none; have eq := symmDiff_eq_bot.mp (eq_bot_iff_forall_not_adj.mpr none)
    exact ne (Subgraph.ext (hn.2.verts_eq_univ.trans hm.2.verts_eq_univ.symm)
      (spanningCoe_inj.mp eq.symm))
  obtain ⟨x, y, xy⟩ := ex
  obtain ⟨p, hp, _⟩ :=
    (hm.symmDiff_isCycles hn).exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
    (c := D.connectedComponentMk x) (v := x) (by simp) ⟨y, xy⟩
  have le : D ≤ G := diff_le
  have small : (p.mapLe le).toSubgraph.spanningCoe ≤ D := fun _ _ h =>
    (Walk.adj_toSubgraph_mapLe le |>.mp h).adj_sub
  refine ⟨x, p.mapLe le, hp.mapLe le, (hm.isAlternating_symmDiff_left hn).mono small, ?_⟩
  rintro ⟨⟨a, b⟩⟩ h ⟨ha, hb⟩
  have adj := small ((p.mapLe le).mem_edges_toSubgraph.mpr h : (p.mapLe le).toSubgraph.Adj a b)
  change ((M.Adj a b ∧ ¬N.Adj a b) ∨ (N.Adj a b ∧ ¬M.Adj a b)) at adj
  exact adj.elim (fun h => h.2 hb) (fun h => h.2 ha)

private lemma flip {u : V} {p : G.Walk u u} (hm : M.IsPerfectMatching) (hp : p.IsCycle)
    (alt : p.toSubgraph.spanningCoe.IsAlternating M.spanningCoe) :
    ∃ N : G.Subgraph, N.IsPerfectMatching ∧ N ≠ M ∧
      ∀ e ∈ M.edgeSet, e ∉ p.edges → e ∈ N.edgeSet := by
  -- Flip only this cycle and transport the result back into the original host graph.
  let D := M.spanningCoe ∆ p.toSubgraph.spanningCoe
  have le : D ≤ G := symmDiff_le_sup.trans (sup_le M.spanningCoe_le p.toSubgraph.spanningCoe_le)
  let N := G.toSubgraph D le
  have hN : N.IsPerfectMatching := by
    apply isPerfectMatching_iff.mpr
    exact isPerfectMatching_iff.mp
      (hm.symmDiff_of_isAlternating alt hp.isCycles_spanningCoe_toSubgraph)
  have ne : N ≠ M := by
    intro eq; have same : D = M.spanningCoe := by
      calc D = N.spanningCoe := by ext; rfl
           _ = _ := congrArg Subgraph.spanningCoe eq
    have bot := symmDiff_eq_left.mp same
    exact eq_bot_iff_forall_not_adj.mp bot _ _ (p.toSubgraph_adj_snd hp.not_nil)
  refine ⟨N, hN, ne, ?_⟩; rintro ⟨⟨a, b⟩⟩ mem miss
  exact Or.inl ⟨mem, fun h => miss (p.mem_edges_toSubgraph.mp h)⟩

/-- **Alternating-cycle criterion for forcing.** A subset $S$ of a perfect matching $M$ of
a finite graph forces $M$ if and only if every $M$-alternating cycle contains an edge of $S$.

Source: Q. Liu and H. Zhang, *Maximizing the Minimum and Maximum Forcing Numbers of Perfect
Matchings of Graphs*, [§1, Lemma 1.1, p. 2](https://arxiv.org/pdf/2011.10172#page=2),
crediting Pachter and Kim for the criterion after deleting the endpoints of $S$. The
edge-intersection formulation is proved here. -/
public theorem isForcingSet_iff_hits_cycles [Finite V] (hm : M.IsPerfectMatching)
    {S : Set (Sym2 V)} (sub : S ⊆ M.edgeSet) : M.IsForcingSet S ↔
      ∀ u (p : G.Walk u u), p.IsCycle → p.toSubgraph.spanningCoe.IsAlternating M.spanningCoe →
        ∃ e ∈ S, e ∈ p.edges := by
  classical
  constructor
  · intro h u p hp alt; by_contra! miss
    obtain ⟨N, hn, ne, keep⟩ := flip hm hp alt
    exact ne (h.2 N hn (fun e he => keep e (sub he) (miss e he)))
  · refine fun hit => ⟨sub, fun N hn keep => ?_⟩; by_contra ne
    obtain ⟨u, p, hp, alt, dis⟩ := different hm hn ne
    obtain ⟨e, he, on⟩ := hit u p hp alt
    exact dis e on ⟨sub he, keep he⟩

private lemma matched_on_cycle {u : V} {p : G.Walk u u} (hp : p.IsCycle)
    (alt : p.toSubgraph.spanningCoe.IsAlternating M.spanningCoe) {v : V} (hv : v ∈ p.support) :
    ∃ w, p.toSubgraph.Adj v w ∧ M.Adj v w := by
  have size := hp.ncard_neighborSet_toSubgraph_eq_two hv
  obtain ⟨a, b, ne, eq⟩ := Set.ncard_eq_two.mp size
  have ha : p.toSubgraph.Adj v a := by change a ∈ p.toSubgraph.neighborSet v; rw [eq]; simp
  have hb : p.toSubgraph.Adj v b := by change b ∈ p.toSubgraph.neighborSet v; rw [eq]; simp
  by_cases h : M.Adj v a
  · exact ⟨a, ha, h⟩
  · exact ⟨b, hb, not_not.mp (fun hn => h ((alt ne ha hb).mpr hn))⟩

/-- **Deleting endpoints of forced edges.** A subset $S$ of a perfect matching $M$ of a finite
graph forces it precisely when deleting all endpoints of edges of $S$ leaves no $M$-alternating
cycle.

Source: Q. Liu and H. Zhang, *Maximizing the Minimum and Maximum Forcing Numbers of Perfect
Matchings of Graphs*, [§1, Lemma 1.1, p. 2](https://arxiv.org/pdf/2011.10172#page=2),
crediting Pachter and Kim. -/
public theorem isForcingSet_iff_hits_endpoints [Finite V] (hm : M.IsPerfectMatching)
    {S : Set (Sym2 V)} (sub : S ⊆ M.edgeSet) : M.IsForcingSet S ↔
      ∀ u (p : G.Walk u u), p.IsCycle → p.toSubgraph.spanningCoe.IsAlternating M.spanningCoe →
        ∃ e ∈ S, ∃ x ∈ p.support, x ∈ e := by
  rw [isForcingSet_iff_hits_cycles hm sub]; constructor
  · intro hit u p hp alt; obtain ⟨⟨⟨a, b⟩⟩, mem, on⟩ := hit u p hp alt
    exact ⟨_, mem, a, p.fst_mem_support_of_mem_edges on, Sym2.mem_mk_left ..⟩
  · intro hit u p hp alt; obtain ⟨⟨⟨a, b⟩⟩, mem, x, hx, he⟩ := hit u p hp alt
    obtain ⟨w, adj, m⟩ := matched_on_cycle hp alt hx
    have ab : M.Adj a b := sub mem
    rcases Sym2.mem_iff.mp he with rfl | rfl
    · have := hm.1.eq_of_adj_left m ab; subst w; exact ⟨_, mem, p.mem_edges_toSubgraph.mp adj⟩
    · have := hm.1.eq_of_adj_left m ab.symm; subst w
      exact ⟨_, mem, p.mem_edges_toSubgraph.mp adj.symm⟩

private lemma shared_endpoint (hm : M.IsMatching) {e f : Sym2 V} (he : e ∈ M.edgeSet)
    (hf : f ∈ M.edgeSet) {v : V} (ve : v ∈ e) (vf : v ∈ f) : e = f := by
  obtain ⟨a, rfl⟩ := ve; obtain ⟨b, rfl⟩ := vf
  have eq : a = b := hm.eq_of_adj_left he hf; rw [eq]

private lemma two_omitted (hm : M.IsPerfectMatching) (hn : N.IsPerfectMatching) (ne : N ≠ M) :
    ∃ e f : Sym2 V, e ∈ M.edgeSet ∧ f ∈ M.edgeSet ∧ e ∉ N.edgeSet ∧ f ∉ N.edgeSet ∧ e ≠ f := by
  classical
  have ex : ∃ a b, M.Adj a b ∧ ¬N.Adj a b := by
    by_contra! le; apply ne; apply Subgraph.ext (hn.2.verts_eq_univ.trans hm.2.verts_eq_univ.symm)
    funext a b; apply propext; refine ⟨fun ab => ?_, le a b⟩
    obtain ⟨c, ac, _⟩ := isPerfectMatching_iff.mp hm a
    exact (hn.1.eq_of_adj_left (le _ _ ac) ab) ▸ ac
  -- Follow an omitted M-edge, a new N-edge, and the M-edge at its far endpoint.
  obtain ⟨a, b, ab, miss⟩ := ex
  obtain ⟨c, ac, _⟩ := isPerfectMatching_iff.mp hn a
  obtain ⟨d, cd, _⟩ := isPerfectMatching_iff.mp hm c
  have cb : c ≠ b := by rintro rfl; exact miss ac
  have ca : c ≠ a := ac.adj_sub.ne.symm
  refine ⟨s(a, b), s(c, d), ab, cd, miss, ?_, ?_⟩
  · intro mem; have eq : a = d := hn.1.eq_of_adj_left ac.symm mem; subst d
    exact cb (hm.1.eq_of_adj_left cd.symm ab)
  · intro eq; have h : c ∈ s(a, b) := eq ▸ Sym2.mem_mk_left c d
    exact (Sym2.mem_iff.mp h).elim ca cb

/-- **Forcing number of a perfect matching.** The forcing number of $M$ in its ambient graph
in a finite graph is the smallest cardinality of a subset of its edges contained in no
other perfect matching.

Source: Q. Liu and H. Zhang, *Maximizing the Minimum and Maximum Forcing Numbers of Perfect
Matchings of Graphs*, [§1, p. 2](https://arxiv.org/pdf/2011.10172#page=2). -/
@[expose] public noncomputable def forcingNumber (M : G.Subgraph) : ℕ :=
  sInf {k | ∃ S : Finset (Sym2 V), M.IsForcingSet S ∧ S.card = k}

private lemma minimum {S : Finset (Sym2 V)} (h : M.IsForcingSet S) : M.forcingNumber ≤ S.card :=
  Nat.sInf_le ⟨S, h, rfl⟩

private lemma attained [Finite V] (hm : M.IsPerfectMatching) :
    ∃ S : Finset (Sym2 V), M.IsForcingSet S ∧ S.card = M.forcingNumber := by
  classical
  have full : M.IsForcingSet M.edgeSet := by
    refine ⟨fun _ h => h, fun N hn keep => ?_⟩; by_contra ne
    obtain ⟨e, _, he, _, miss, _⟩ := two_omitted hm hn ne; exact miss (keep he)
  apply Nat.sInf_mem (s := {k | ∃ S : Finset (Sym2 V), M.IsForcingSet S ∧ S.card = k})
  exact ⟨_, M.edgeSet.toFinite.toFinset, by simpa using full, rfl⟩

/-- **Cardinality certificates for the forcing number.** The forcing number of a perfect
matching is at most $k$ if and only if a forcing set with at most $k$ edges exists.

Source: Q. Liu and H. Zhang, *Maximizing the Minimum and Maximum Forcing Numbers of Perfect
Matchings of Graphs*, [§1, p. 2](https://arxiv.org/pdf/2011.10172#page=2), for the minimum
in the definition. -/
public theorem forcingNumber_le_iff [Finite V] (hm : M.IsPerfectMatching) {k : ℕ} :
    M.forcingNumber ≤ k ↔ ∃ S : Finset (Sym2 V), M.IsForcingSet S ∧ S.card ≤ k := by
  obtain ⟨S, hs, eq⟩ := attained hm
  exact ⟨fun le => ⟨S, hs, eq.trans_le le⟩, fun ⟨_, h, le⟩ => (minimum h).trans le⟩

/-- **Alternating-cycle packing bound for forcing.** The size of a family of alternating
cycles with pairwise disjoint sets of matching edges is a lower bound on the forcing number.
In particular this applies to vertex-disjoint alternating cycles.

Source: Q. Liu and H. Zhang, *Maximizing the Minimum and Maximum Forcing Numbers of Perfect
Matchings of Graphs*, [§1, immediately after Lemma 1.1, p. 2](https://arxiv.org/pdf/2011.10172#page=2),
for vertex-disjoint cycles. The matching-edge formulation is not stated there and is proved here. -/
public theorem card_le_forcingNumber_of_cycles [Finite V] (hm : M.IsPerfectMatching)
    {ι : Type*} [Fintype ι] {u : ι → V} (p : ∀ i, G.Walk (u i) (u i))
    (cycle : ∀ i, (p i).IsCycle)
    (alt : ∀ i, (p i).toSubgraph.spanningCoe.IsAlternating M.spanningCoe)
    (sep : ∀ i j, i ≠ j → ∀ e ∈ M.edgeSet, e ∈ (p i).edges → e ∉ (p j).edges) :
    Fintype.card ι ≤ M.forcingNumber := by
  classical
  obtain ⟨S, hs, size⟩ := attained hm
  have hit := (isForcingSet_iff_hits_cycles hm hs.1).mp hs
  choose f mem on using fun i => hit (u i) (p i) (cycle i) (alt i)
  have inj : Function.Injective f := by
    intro i j eq; by_contra ne
    exact sep i j ne _ (hs.1 (mem i)) (on i) (eq ▸ on j)
  rw [← size, ← Finset.card_univ (α := ι)]
  exact card_le_card_of_injOn f (fun i _ => mem i) inj.injOn

/-- **All but one matching edge suffice.** In a finite graph, a perfect matching with $n$
edges has forcing number at most $n-1$, with natural subtraction for the empty graph.

Source: Q. Liu and H. Zhang, *Maximizing the Minimum and Maximum Forcing Numbers of Perfect
Matchings of Graphs*, [§1, p. 4, before Theorem 1.3](https://arxiv.org/pdf/2011.10172#page=4),
for the nonempty case. The empty boundary case is not stated there and is proved here. -/
public theorem forcingNumber_le_pred [Finite V] (hm : M.IsPerfectMatching) :
    M.forcingNumber ≤ M.edgeSet.ncard - 1 := by
  classical
  let E := M.edgeSet.toFinite.toFinset
  have card : E.card = M.edgeSet.ncard := Set.ncard_eq_toFinset_card .. |>.symm
  obtain ⟨S, hs, val⟩ := attained hm
  have sub : S ⊆ E := fun _ mem => M.edgeSet.toFinite.mem_toFinset.mpr (hs.1 mem)
  by_cases non : E.Nonempty
  · obtain ⟨e, he⟩ := non
    have force : M.IsForcingSet (E.erase e) := by
      refine ⟨fun f hf => M.edgeSet.toFinite.mem_toFinset.mp (mem_erase.mp hf).2,
        fun N hn keep => ?_⟩
      by_contra ne
      obtain ⟨f, g, hf, hg, mf, mg, fg⟩ := two_omitted hm hn ne
      have only {a} (ha : a ∈ M.edgeSet) (miss : a ∉ N.edgeSet) : a = e := by
        by_contra neq
        exact miss (keep (mem_erase.mpr ⟨neq, M.edgeSet.toFinite.mem_toFinset.mpr ha⟩))
      exact fg ((only hf mf).trans (only hg mg).symm)
    simpa [card_erase_of_mem he, card] using minimum force
  · have zero := Finset.not_nonempty_iff_eq_empty.mp non
    have small := card_le_card sub; rw [zero, card_empty] at small; omega

/-- **Largest forcing number via alternating cycles on pairs of matching edges.** For a
perfect matching $M$ with $n\ge2$ edges, its forcing number is $n-1$ exactly when the
endpoints of each two distinct edges of $M$ contain an $M$-alternating cycle.

Source: Q. Liu and H. Zhang, *Maximizing the Minimum and Maximum Forcing Numbers of Perfect
Matchings of Graphs*, [§2, first criterion of Lemma 2.2, pp. 4–5](https://arxiv.org/pdf/2011.10172#page=4).
This is the criterion for a fixed matching, as in the proof; not the further minimality claim. -/
public theorem forcingNumber_eq_pred_iff [Finite V] (hm : M.IsPerfectMatching)
    (two : 2 ≤ M.edgeSet.ncard) : M.forcingNumber = M.edgeSet.ncard - 1 ↔
      ∀ e ∈ M.edgeSet, ∀ f ∈ M.edgeSet, e ≠ f → ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧
        p.toSubgraph.spanningCoe.IsAlternating M.spanningCoe ∧ ∀ x ∈ p.support, x ∈ e ∨ x ∈ f := by
  classical
  let E := M.edgeSet.toFinite.toFinset
  have card : E.card = M.edgeSet.ncard := Set.ncard_eq_toFinset_card .. |>.symm
  have mem (a) : a ∈ E ↔ a ∈ M.edgeSet := M.edgeSet.toFinite.mem_toFinset
  constructor
  · intro high e he f hf ne
    -- Omitting both e and f specifies too few edges to force the matching.
    let S := E \ {e, f}
    have small : S.card = E.card - 2 := by
      rw [card_sdiff_of_subset, card_pair ne]; simpa [insert_subset_iff, mem] using And.intro he hf
    have sub : (S : Set _) ⊆ M.edgeSet := fun a ha => (mem a).mp (mem_sdiff.mp ha).1
    have no : ¬M.IsForcingSet S := by intro h; have := minimum h; omega
    rw [isForcingSet_iff_hits_endpoints hm sub] at no; push Not at no
    obtain ⟨u, p, hp, alt, avoids⟩ := no
    refine ⟨u, p, hp, alt, fun x hx => ?_⟩
    obtain ⟨y, _, m⟩ := matched_on_cycle hp alt hx
    by_contra! outside
    have h : s(x, y) ∈ S := mem_sdiff.mpr ⟨(mem _).mpr m, by
      simp only [mem_insert, mem_singleton]; rintro (eq | eq) <;> subst_vars <;> simp_all⟩
    exact avoids _ h x hx (Sym2.mem_mk_left ..)
  · intro pairCycle
    -- A minimum forcing set cannot omit two matching edges that support a cycle.
    apply le_antisymm (forcingNumber_le_pred hm)
    obtain ⟨S, hs, val⟩ := attained hm; by_contra! small
    have sub : S ⊆ E := fun a ha => (mem a).mpr (hs.1 ha)
    have large : 1 < (E \ S).card := by rw [card_sdiff_of_subset sub]; omega
    obtain ⟨e, f, he, hf, ne⟩ := one_lt_card_iff.mp large
    obtain ⟨u, p, hp, alt, inside⟩ := pairCycle e ((mem e).mp (mem_sdiff.mp he).1) f
      ((mem f).mp (mem_sdiff.mp hf).1) ne
    obtain ⟨g, hg, x, hx, xg⟩ := (isForcingSet_iff_hits_endpoints hm hs.1).mp hs u p hp alt
    obtain xe | xf := inside x hx
    · apply (mem_sdiff.mp he).2
      exact (shared_endpoint hm.1 (hs.1 hg) ((mem e).mp (mem_sdiff.mp he).1) xg xe ▸ hg)
    · apply (mem_sdiff.mp hf).2
      exact (shared_endpoint hm.1 (hs.1 hg) ((mem f).mp (mem_sdiff.mp hf).1) xg xf ▸ hg)

end SimpleGraph.Subgraph
