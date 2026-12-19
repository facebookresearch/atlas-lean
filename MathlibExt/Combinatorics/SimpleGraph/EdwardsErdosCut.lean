/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Density
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import MathlibExt.Combinatorics.SimpleGraph.EdgeBoundary
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

/-!
# The Edwards–Erdős lower bound on maximum cuts

Maximize the size of a connected vertex set that leaves at least one edge outside.
The remaining vertices induce a star: every boundary vertex meets every remaining edge,
by maximality, and an isolated vertex there would contradict connectedness. Cut the
star completely and flip its two sides, if needed, to take at least half its boundary.
-/

namespace SimpleGraph

section FinsetCuts

open Finset

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private abbrev conn (S : Finset V) := (G.induce (S : Set V)).Connected
private abbrev outsideEdge (S B : Finset V) := ∃ u ∈ S, u ∉ B ∧ ∃ v ∈ S, v ∉ B ∧ G.Adj u v
private abbrev meets (S : Finset V) (b : V) := ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → u = b ∨ v = b

omit [DecidableEq V] [DecidableRel G.Adj] in
private lemma boundary {S B : Finset V} (c : conn G S) (sub : B ⊆ S) {v w : V}
    (vb : v ∈ B) (ws : w ∈ S) (wb : w ∉ B) : ∃ x ∈ B, ∃ y ∈ S, y ∉ B ∧ G.Adj x y := by
  obtain ⟨x, hx, y, hy, adj⟩ := c.preconnected.exists_adj_of_mem_of_notMem
    (s := {z | z.val ∈ B}) (u := ⟨v, sub vb⟩) (v := ⟨w, ws⟩) vb wb
  exact ⟨x.val, hx, y.val, y.property, hy, adj⟩

-- An induced star can be peeled while leaving a nonempty connected remainder, unless
-- a single vertex already meets every edge. Only finite subsets, not an ordering, matter.
omit [DecidableRel G.Adj] in
private lemma peel {S : Finset V} (cs : conn G S)
    (notStar : ¬∃ b ∈ S, meets G S b) : ∃ B ⊆ S, conn G B ∧ 2 ≤ (S \ B).card ∧
      ∃ b ∈ S \ B, meets G (S \ B) b ∧ ∀ z ∈ S \ B, z ≠ b → G.Adj b z := by
  classical
  let candidates := S.powerset.filter (fun B => conn G B ∧ outsideEdge G S B)
  obtain ⟨a, ha⟩ := cs.nonempty
  have no : ¬meets G S a := fun h => notStar ⟨a, ha, h⟩
  change ¬∀ u ∈ S, ∀ v ∈ S, G.Adj u v → u = a ∨ v = a at no
  push Not at no; obtain ⟨u, hu, v, hv, uv, ua, va⟩ := no
  have seed : {a} ∈ candidates := by
    apply mem_filter.mpr; refine ⟨mem_powerset.mpr (singleton_subset_iff.mpr ha), ?_, ?_⟩
    · have eq : (({a} : Finset V) : Set V) = {a} := by ext; simp
      change (G.induce _).Connected; rw [eq, induce_singleton_eq_top]; exact connected_top
    · exact ⟨u, hu, by simp [ua], v, hv, by simp [va], uv⟩
  obtain ⟨B, chosen, largest⟩ := exists_max_image candidates card ⟨_, seed⟩
  obtain ⟨inPow, cB, i, hi, ni, j, hj, nj, ij⟩ := mem_filter.mp chosen
  have bs := mem_powerset.mp inPow
  obtain ⟨v, hv⟩ := cB.nonempty
  obtain ⟨x, hx, b, hb, out, xb⟩ := boundary G cs bs hv hi ni
  have cover {w x} (ws : w ∈ S) (wb : w ∉ B) (xin : x ∈ B) (xw : G.Adj x w) :
      meets G (S \ B) w := by
    intro u hu v hv adj; by_contra! avoid
    have c' : conn G (insert w B) := by
      have csingle : (G.induce ({w} : Set V)).Preconnected := by simp [preconnected_top]
      have eq : ((insert w B : Finset V) : Set V) = ({w} : Set V) ∪ B := by ext; simp
      change (G.induce _).Connected; rw [eq]; exact
        connected_induce_union csingle cB.preconnected (Set.mem_singleton w) xin xw.symm
    have new : insert w B ∈ candidates := mem_filter.mpr
      ⟨mem_powerset.mpr (insert_subset ws bs), c',
      u, (mem_sdiff.mp hu).1, by simp [avoid.1, (mem_sdiff.mp hu).2],
      v, (mem_sdiff.mp hv).1, by simp [avoid.2, (mem_sdiff.mp hv).2], adj⟩
    have h := largest _ new; rw [card_insert_of_notMem wb] at h; omega
  -- Every edge outside B meets b. A nonneighbor of b there would either be adjacent
  -- to B (so it too meets every outside edge), or be isolated in the connected graph.
  have star := cover hb out hx xb
  refine ⟨B, bs, cB, one_lt_card_iff.mpr ⟨i, j, mem_sdiff.mpr ⟨hi, ni⟩,
    mem_sdiff.mpr ⟨hj, nj⟩, ij.ne⟩, b, mem_sdiff.mpr ⟨hb, out⟩, star, ?_⟩
  intro z hz zb; by_contra missing
  have zs := (mem_sdiff.mp hz).1; have zo := (mem_sdiff.mp hz).2
  obtain ⟨w, hw, t, ts, nt, zt⟩ := boundary G cs (singleton_subset_iff.mpr zs)
    (mem_singleton_self z) (bs hx) (by intro e; exact zo ((mem_singleton.mp e) ▸ hx))
  have eq : w = z := mem_singleton.mp hw; subst w
  by_cases inside : t ∈ B
  · have also := cover zs zo inside zt.symm
    have iu := mem_sdiff.mpr ⟨hi, ni⟩; have ju := mem_sdiff.mpr ⟨hj, nj⟩
    have one := star i iu j ju ij; have two := also i iu j ju ij
    grind [adj_comm]
  · have incident := star z hz t (mem_sdiff.mpr ⟨ts, inside⟩) zt
    exact incident.elim zb (fun eq => missing (eq ▸ zt.symm))

-- On ordered adjacent pairs use +1 for crossing and -1 for uncut. On the full graph
-- the total is four times the cut size minus twice the number of edges.
private def sign (f : V → Bool) (x y : V) : ℤ :=
  if G.Adj x y then if f x = f y then -1 else 1 else 0
private abbrev score (X Y : Finset V) (f : V → Bool) := ∑ x ∈ X, ∑ y ∈ Y, sign G f x y

omit [DecidableEq V] in
private lemma score_sym (X Y : Finset V) (f : V → Bool) : score G X Y f = score G Y X f := by
  unfold score; rw [sum_comm]; apply sum_congr rfl; intro y _; apply sum_congr rfl; intro x _
  simp [sign, G.adj_comm x y, eq_comm]

private lemma glue (B C : Finset V) (dis : Disjoint B C) (f g : V → Bool) :
    ∃ h : V → Bool, score G B B f + score G C C g ≤ score G (B ∪ C) (B ∪ C) h := by
  classical
  let h (flip : Bool) (x : V) := if x ∈ B then f x else if flip then !(g x) else g x
  have parts (flip : Bool) : score G (B ∪ C) (B ∪ C) (h flip) = score G B B f + score G C C g +
      2 * score G B C (h flip) := by
    have old : score G B B (h flip) = score G B B f := by
      apply sum_congr rfl; intro x hx; apply sum_congr rfl; intro y hy; simp [sign, h, hx, hy]
    have new : score G C C (h flip) = score G C C g := by
      apply sum_congr rfl; intro x hx; apply sum_congr rfl; intro y hy
      have nx := (Finset.disjoint_left.mp dis.symm) hx
      have ny := (Finset.disjoint_left.mp dis.symm) hy
      cases flip <;> simp [sign, h, nx, ny]
    simp only [score, sum_union dis, sum_add_distrib]
    change score G B B (h flip) + score G B C (h flip) +
      (score G C B (h flip) + score G C C (h flip)) = _
    rw [show score G C B (h flip) = _ from score_sym G C B (h flip), old, new]; ring
  have opposite : score G B C (h true) = -score G B C (h false) := by
    simp only [score, ← sum_neg_distrib]
    apply sum_congr rfl; intro x hx; apply sum_congr rfl; intro y hy
    have ny := (Finset.disjoint_left.mp dis.symm) hy
    cases fx : f x <;> cases gy : g y <;> by_cases adj : G.Adj x y <;>
      simp [sign, h, hx, ny, fx, gy, adj]
  by_cases positive : 0 ≤ score G B C (h false)
  · exact ⟨h false, by rw [parts]; omega⟩
  · exact ⟨h true, by rw [parts, opposite]; omega⟩

private lemma star_score (C : Finset V) {b : V} (bc : b ∈ C) (star : meets G C b)
    (all : ∀ z ∈ C, z ≠ b → G.Adj b z) :
    score G C C (fun x => decide (x = b)) = 2 * ((C.card : ℤ) - 1) := by
  classical
  let f (x : V) := decide (x = b)
  have center : ∑ y ∈ C, sign G f b y = ((C.erase b).card : ℤ) := by
    rw [← sum_erase_add _ _ bc, show sign G f b b = 0 by simp [sign]]; rw [add_zero]
    have each (y) (hy : y ∈ C.erase b) : (if G.Adj b y then if decide (b = b) = decide (y = b)
        then (-1 : ℤ) else 1 else 0) = 1 := by
      have ⟨ne, mem⟩ := mem_erase.mp hy; simp [ne, all y mem ne]
    change (∑ y ∈ C.erase b, if G.Adj b y then
      if decide (b = b) = decide (y = b) then (-1 : ℤ) else 1 else 0) = _
    rw [sum_congr rfl each]; simp
  have leaf (x) (hx : x ∈ C.erase b) : ∑ y ∈ C, sign G f x y = 1 := by
    obtain ⟨ne, mem⟩ := mem_erase.mp hx
    rw [sum_eq_single b]
    · simp [sign, f, ne, (all x mem ne).symm]
    · intro y hy yb; have no : ¬G.Adj x y := fun h => (star x mem y hy h).elim ne yb
      simp [sign, no]
    · simp [bc]
  change (∑ x ∈ C, ∑ y ∈ C, sign G f x y) = _
  rw [← sum_erase_add _ _ bc, center, sum_congr rfl leaf]
  simp only [sum_const, nsmul_eq_mul, mul_one]
  have ct := card_erase_add_one bc; omega

omit [DecidableEq V] in
private lemma connected_score (S : Finset V) (cs : conn G S) :
    ∃ f : V → Bool, (S.card : ℤ) ≤ score G S S f + 1 := by
  classical
  by_cases base : ∃ b ∈ S, meets G S b
  · obtain ⟨b, hb, star⟩ := base
    have all (z) (hz : z ∈ S) (ne : z ≠ b) : G.Adj b z := by
      obtain ⟨u, hu, v, hv, _, adj⟩ := boundary G cs (singleton_subset_iff.mpr hz)
        (mem_singleton_self z) hb (by simpa using ne.symm)
      have eq : u = z := mem_singleton.mp hu; subst u
      exact (star z hz v hv adj).elim (fun e => (ne e).elim) (fun e => e ▸ adj.symm)
    refine ⟨fun z => decide (z = b), ?_⟩; rw [star_score G S hb star all]
    have := card_pos.mpr (show S.Nonempty from ⟨b, hb⟩)
    omega
  obtain ⟨B, bs, cb, two, b, hb, star, all⟩ := peel G cs base
  have proper : B.card < S.card := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨bs, fun eq =>
    (mem_sdiff.mp hb).2 (eq ▸ (mem_sdiff.mp hb).1)⟩)
  -- Cutting a star on t ≥ 2 vertices completely gives score 2(t-1) ≥ t, enough
  -- to pay for all t newly added vertices. The boundary has nonnegative score after a flip.
  obtain ⟨f, bound⟩ := connected_score B cb
  obtain ⟨h, gain⟩ := glue G B (S \ B) disjoint_sdiff_self_right f (fun z => decide (z = b))
  rw [Finset.union_sdiff_of_subset bs, star_score G _ hb star all] at gain
  have count := card_sdiff_add_card_eq_card bs
  exact ⟨h, by omega⟩
termination_by S.card

variable [Fintype V]

private def side (f : V → Bool) := univ.filter (fun x => f x = true)

private lemma score_cut (f : V → Bool) : score G univ univ f =
    4 * ((G.interedges (side f) (side f)ᶜ).card : ℤ) - 2 * (G.edgeFinset.card : ℤ) := by
  classical
  let E (x y : V) : ℤ := if G.Adj x y then 1 else 0
  let W (x y : V) : ℤ := if f x = true ∧ f y = false ∧ G.Adj x y then 1 else 0
  have pair (x y) : sign G f x y = 2 * (W x y + W y x) - E x y := by
    by_cases h : G.Adj x y <;> cases fx : f x <;> cases fy : f y <;>
      simp [sign, E, W, G.adj_comm y x, fx, fy, h]
  have weight : ∑ x, ∑ y, W x y = ((G.interedges (side f) (side f)ᶜ).card : ℤ) := by
    let P := (univ : Finset V) ×ˢ (univ : Finset V)
    have eq : G.interedges (side f) (side f)ᶜ =
        P.filter (fun p => f p.1 = true ∧ f p.2 = false ∧ G.Adj p.1 p.2) := by
      ext ⟨x, y⟩; simp [mem_interedges_iff, side, P]
    rw [eq, card_filter, sum_product]; push_cast; rfl
  have edges : ∑ x, ∑ y, E x y = 2 * (G.edgeFinset.card : ℤ) := by
    have row (x) : ∑ y, E x y = (G.degree x : ℤ) := by
      rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
      simp only [card_filter]; push_cast; rfl
    simp_rw [row]; exact_mod_cast G.sum_degrees_eq_twice_card_edges
  have rev : (∑ x, ∑ y, W y x) = ∑ x, ∑ y, W x y := sum_comm
  simp only [score, pair, sum_sub_distrib, ← mul_sum, sum_add_distrib, rev, weight, edges]; ring

/-- **Edwards–Erdős maximum-cut bound.** A connected finite simple graph with $n$ vertices
and $m$ edges admits a cut crossing at least $m/2+(n-1)/4$ edges. The edges are counted once
from the chosen side to its complement.

Source: Edwards' bound, as stated in Crowston–Jones–Mnich, *Max-Cut Parameterized Above the
Edwards–Erdős Bound*, [§1, (1), p. 2](https://arxiv.org/pdf/1112.3506#page=2). -/
public theorem Connected.exists_edwards_erdos_cut (hg : G.Connected) : ∃ A : Finset V,
    2 * G.edgeFinset.card + Fintype.card V ≤ 4 * (G.interedges A Aᶜ).card + 1 := by
  classical
  have h : conn G univ := by
    rw [conn, Finset.coe_univ]
    exact hg.map (G.induceUnivIso.symm.toHom) G.induceUnivIso.symm.surjective
  obtain ⟨f, score⟩ := connected_score G univ h
  rw [score_cut, card_univ] at score; exact ⟨side f, by omega⟩

private noncomputable abbrev block (c : G.ConnectedComponent) := c.supp.toFinite.toFinset

omit [DecidableEq V] [DecidableRel G.Adj] in
private lemma sum_blocks {R : Type*} [AddCommMonoid R] [Fintype G.ConnectedComponent]
    (f : V → R) : ∑ c, ∑ x ∈ block G c, f x = ∑ x, f x := by
  classical
  have eq (c : G.ConnectedComponent) :
      block G c = univ.filter (fun x => G.connectedComponentMk x = c) := by
    ext; simp [block]
  simp_rw [eq]; exact Finset.sum_fiberwise univ G.connectedComponentMk f

omit [DecidableEq V] [DecidableRel G.Adj] in
private lemma block_size [Fintype G.ConnectedComponent] :
    ∑ c, (block G c).card = Fintype.card V := by
  simpa only [block, ← Set.ncard_eq_toFinset_card, Nat.card_eq_fintype_card] using
    G.sum_connectedComponent_ncard_supp

omit [DecidableEq V] [DecidableRel G.Adj] in
private lemma block_nonempty (c : G.ConnectedComponent) : (block G c).Nonempty := by
  obtain ⟨x, hx⟩ := c.nonempty_supp; exact ⟨x, c.supp.toFinite.mem_toFinset.mpr hx⟩

/-- **Maximum-cut bound with a component correction.** A finite simple graph on $n$ vertices
with $m$ edges and $t$ connected components has a cut of size at least $m/2+(n-t)/4$.
Each isolated vertex counts as one component.

Source: Edwards' bound, as stated in Crowston–Jones–Mnich, *Max-Cut Parameterized Above the
Edwards–Erdős Bound*, [§1, immediately after (1), p. 2](https://arxiv.org/pdf/1112.3506#page=2),
including the correction for the number of components. -/
public theorem exists_edwards_erdos_cut_components : ∃ A : Finset V,
    2 * G.edgeFinset.card + Fintype.card V ≤
      4 * (G.interedges A Aᶜ).card + Nat.card G.ConnectedComponent := by
  classical
  let := Fintype.ofFinite G.ConnectedComponent
  have localCuts (c : G.ConnectedComponent) := connected_score G (block G c)
    (by have eq : ((block G c : Finset V) : Set V) = c.supp := by ext; simp [block]
        change (G.induce _).Connected; rw [eq]; exact c.connected_toSimpleGraph)
  choose f good using localCuts
  let h (x : V) := f (G.connectedComponentMk x) x
  have row (c : G.ConnectedComponent) (x) (hx : x ∈ block G c) :
      ∑ y ∈ block G c, sign G (f c) x y = ∑ y, sign G h x y := by
    have xc : G.connectedComponentMk x = c := c.supp.toFinite.mem_toFinset.mp hx
    rw [← sum_subset (subset_univ (block G c)) (fun y _ hy => ?_)]
    · apply sum_congr rfl; intro y hy
      have yc : G.connectedComponentMk y = c := c.supp.toFinite.mem_toFinset.mp hy
      simp [sign, h, xc, yc]
    · have no : ¬G.Adj x y := fun adj => hy (c.supp.toFinite.mem_toFinset.mpr
        ((c.mem_supp_congr_adj adj).mp xc))
      simp [sign, no]
  have scores : ∑ c, score G (block G c) (block G c) (f c) = score G univ univ h := by
    change _ = ∑ x, ∑ y, sign G h x y
    rw [← sum_blocks G (fun x => ∑ y, sign G h x y)]
    exact sum_congr rfl (fun c _ => sum_congr rfl (row c))
  have total := sum_le_sum (s := univ) (fun c _ => good c)
  rw [sum_add_distrib, scores, score_cut, ← Nat.cast_sum, block_size] at total
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one] at total
  refine ⟨side h, ?_⟩; rw [Nat.card_eq_fintype_card]; omega

omit [DecidableEq V] in
private lemma rank_edge_bound [Fintype G.ConnectedComponent] :
    let k := Fintype.card V - Fintype.card G.ConnectedComponent
    2 * G.edgeFinset.card ≤ k * (k + 1) := by
  classical
  -- Each component of order d+1 contributes at most d(d+1) to the degree sum.
  -- Since the sum of these d is k, the combined contribution is at most k(k+1).
  intro k; let d (c : G.ConnectedComponent) := (block G c).card - 1
  have size (c) : d c + 1 = (block G c).card :=
    Nat.sub_add_cancel (card_pos.mpr (block_nonempty G c))
  have total : ∑ c, d c = k := by
    have eq := block_size G; simp_rw [← size, sum_add_distrib] at eq; simp at eq
    dsimp [k]; omega
  have small (c : G.ConnectedComponent) : d c ≤ k := by
    rw [← total]; exact single_le_sum (fun i _ => Nat.zero_le (d i)) (mem_univ c)
  have bound (c : G.ConnectedComponent) : 2 * c.toSimpleGraph.edgeSet.ncard ≤ d c * (k + 1) := by
    let _ := Fintype.ofFinite c
    have dsize : Fintype.card c = d c + 1 := by
      rw [size, block, ← Set.ncard_eq_toFinset_card, c.ncard_supp, Nat.card_eq_fintype_card]
    have h := c.toSimpleGraph.card_edgeFinset_le_card_choose_two
    rw [dsize, Nat.choose_two_right, Nat.add_sub_cancel] at h
    rw [← Set.fintypeCard_eq_ncard, c.toSimpleGraph.card_edgeSet]
    calc 2 * c.toSimpleGraph.edgeFinset.card ≤ (d c + 1) * d c := by omega
         _ ≤ d c * (k + 1) := by rw [mul_comm]; gcongr; exact small c
  have he := G.sum_connectedComponent_ncard_edgeSet
  rw [← Set.fintypeCard_eq_ncard G.edgeSet, G.card_edgeSet] at he
  rw [← he, Finset.mul_sum]
  exact (sum_le_sum fun c _ ↦ bound c).trans_eq (by rw [← sum_mul, total])

/-- **Edwards' bound in terms of the edge count.** Every finite simple graph with $m$ edges
has a cut crossing at least $m/2+(\sqrt{8m+1}-1)/8$ edges, without a connectedness assumption.

Source: C. S. Edwards, *Some Extremal Properties of Bipartite Subgraphs* (1973),
[§24, p. 485](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/S0008414X00050501#page=11). -/
public theorem exists_edwards_cut_sqrt : ∃ A : Finset V,
    (G.edgeFinset.card : ℝ) / 2 + (Real.sqrt (8 * G.edgeFinset.card + 1) - 1) / 8 ≤
      (G.interedges A Aᶜ).card := by
  classical
  let := Fintype.ofFinite G.ConnectedComponent
  obtain ⟨A, cut⟩ := G.exists_edwards_erdos_cut_components; rw [Nat.card_eq_fintype_card] at cut
  let k := Fintype.card V - Fintype.card G.ConnectedComponent
  have count : 2 * G.edgeFinset.card + k ≤ 4 * (G.interedges A Aᶜ).card := by
    have le : Fintype.card G.ConnectedComponent ≤ Fintype.card V := Fintype.card_le_of_surjective
      G.connectedComponentMk (fun c => c.exists_rep)
    dsimp [k]; omega
  have edgeNat : 2 * G.edgeFinset.card ≤ k * (k + 1) := rank_edge_bound G
  have edge : 2 * (G.edgeFinset.card : ℝ) ≤ (k : ℝ) * (k + 1) := by exact_mod_cast edgeNat
  have root : Real.sqrt (8 * G.edgeFinset.card + 1) ≤ 2 * (k : ℝ) + 1 := by
    apply (Real.sqrt_le_iff).mpr; exact ⟨by positivity, by nlinarith only [edge]⟩
  have q : 2 * (G.edgeFinset.card : ℝ) + k ≤ 4 * ((G.interedges A Aᶜ).card : ℝ) := by
    exact_mod_cast count
  exact ⟨A, by linarith⟩

private lemma clique_cut (A : Finset V) : ((⊤ : SimpleGraph V).interedges A Aᶜ).card =
    A.card * Aᶜ.card := by
  have h := (⊤ : SimpleGraph V).card_interedges_add_card_interedges_compl
    (disjoint_compl_right (a := A))
  simpa [interedges_def, Rel.interedges] using h

/-- **Sharpness on cliques of odd order.** In a complete graph on $2k+1$ vertices, some cut
crosses $k(k+1)$ edges, no cut crosses more, and a cut attains this size exactly when its
chosen side has $k$ or $k+1$ vertices. This value equals $m/2+(n-1)/4$.

Sources:
- Edwards' bound is tight on odd cliques, as stated in Crowston–Jones–Mnich, *Max-Cut
  Parameterized Above the Edwards–Erdős Bound*, [§1, after (1), p. 2](https://arxiv.org/pdf/1112.3506#page=2).
- C. S. Edwards, *Some Extremal Properties of Bipartite Subgraphs* (1973),
  [(19.1), p. 483](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/S0008414X00050501#page=9),
  for the optimum and a balanced cut attaining it. The characterization of every maximizing
  cut by its side sizes is proved here. -/
public theorem edwards_erdos_odd_clique (k : ℕ) (order : Fintype.card V = 2 * k + 1) :
    let K := (⊤ : SimpleGraph V)
    (∃ A : Finset V, (K.interedges A Aᶜ).card = k * (k + 1)) ∧
      4 * (k * (k + 1)) + 1 = 2 * K.edgeFinset.card + Fintype.card V ∧
      ∀ A : Finset V, (K.interedges A Aᶜ).card ≤ k * (k + 1) ∧
        ((K.interedges A Aᶜ).card = k * (k + 1) ↔ A.card = k ∨ A.card = k + 1) := by
  classical
  dsimp only
  obtain ⟨A, _, sz⟩ := exists_subset_card_eq (s := (univ : Finset V)) (n := k)
    (by rw [card_univ, order]; omega)
  refine ⟨⟨A, by rw [clique_cut, card_compl, order, sz]; congr 1; omega⟩, ?_, ?_⟩
  · rw [card_edgeFinset_top_eq_card_choose_two, order, Nat.choose_two_right]
    have h : (2 * k + 1) * (2 * k + 1 - 1) = ((2 * k + 1) * k) * 2 := by
      rw [Nat.add_sub_cancel]; ring
    rw [h, Nat.mul_div_cancel _ (by decide : 0 < 2)]; ring
  · intro A; rw [clique_cut]
    have sum : A.card + Aᶜ.card = 2 * k + 1 := by
      rw [card_compl, ← order]; have := A.card_le_univ; omega
    have id : (k : ℤ) * (k + 1) - (A.card : ℤ) * Aᶜ.card =
        ((A.card : ℤ) - k) * ((A.card : ℤ) - (k + 1)) := by
      have s : (A.card : ℤ) + Aᶜ.card = 2 * k + 1 := by exact_mod_cast sum
      nlinarith only [congrArg ((A.card : ℤ) * ·) s]
    have pos : 0 ≤ ((A.card : ℤ) - k) * ((A.card : ℤ) - (k + 1)) := by
      rcases le_or_gt A.card k with h | h
      · apply mul_nonneg_of_nonpos_of_nonpos <;> omega
      · apply mul_nonneg <;> omega
    refine ⟨by exact_mod_cast (show (A.card : ℤ) * Aᶜ.card ≤ k * (k + 1 : ℤ) by omega), ?_⟩
    constructor
    · intro eq; have same : (A.card : ℤ) * Aᶜ.card = k * (k + 1 : ℤ) := by exact_mod_cast eq
      have z := mul_eq_zero.mp (show ((A.card : ℤ) - k) * ((A.card : ℤ) - (k + 1)) = 0 by omega)
      omega
    · rintro (h | h)
      · have c : Aᶜ.card = k + 1 := by omega
        rw [h, c]
      · have c : Aᶜ.card = k := by omega
        rw [h, c, Nat.mul_comm]

/-- **Crossing pairs count the edges of the cut subgraph.** In a finite simple graph, the number
of ordered adjacent pairs with first vertex in $A$ and second vertex outside $A$ equals the
number of edges in the spanning subgraph consisting of all edges between the two sides.

Source: Crowston–Jones–Mnich, *Max-Cut Parameterized Above the Edwards–Erdős Bound*,
[§1, p. 1](https://arxiv.org/pdf/1112.3506#page=1), for cut size as the number of edges
in the bipartite subgraph. -/
public theorem card_interedges_compl_eq_ncard_between (A : Finset V) :
    (G.interedges A Aᶜ).card = (G.between (A : Set V) (A : Set V)ᶜ).edgeSet.ncard := by
  classical
  let H := G.between (A : Set V) (A : Set V)ᶜ
  change (G.interedges A Aᶜ).card = H.edgeSet.ncard
  rw [← Set.fintypeCard_eq_ncard, H.card_edgeSet]
  apply Finset.card_bij (fun e _ ↦ s(e.1, e.2))
  · rintro ⟨u, v⟩ he
    obtain ⟨hu, hv, hadj⟩ := G.mem_interedges_iff.mp he
    exact mem_edgeFinset.mpr (H.mem_edgeSet.mpr ⟨hadj, Or.inl ⟨hu, mem_compl.mp hv⟩⟩)
  · rintro ⟨u, v⟩ huv ⟨x, y⟩ hxy eq
    rcases Sym2.eq_iff.mp eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact False.elim ((mem_compl.mp (G.mem_interedges_iff.mp hxy).2.1)
        (G.mem_interedges_iff.mp huv).1)
  · intro e
    induction e using Sym2.ind with
    | _ x y =>
      intro he
      obtain ⟨h, (⟨hx, hy⟩ | ⟨hx, hy⟩)⟩ := H.mem_edgeSet.mp (mem_edgeFinset.mp he)
      · exact ⟨(x, y), G.mem_interedges_iff.mpr ⟨hx, mem_compl.mpr hy, h⟩, rfl⟩
      · exact ⟨(y, x), G.mem_interedges_iff.mpr ⟨hy, mem_compl.mpr hx, h.symm⟩, Sym2.eq_swap⟩

end FinsetCuts

variable {V : Type*} [Finite V] (G : SimpleGraph V)

/-- **A large bipartite subgraph with a component correction.** Every finite simple graph on
$n$ vertices with $m$ edges and $t$ connected components has a spanning bipartite subgraph
with at least $m/2+(n-t)/4$ edges. Each isolated vertex counts as one component.

Source: Edwards' bound, as stated in Crowston–Jones–Mnich, *Max-Cut Parameterized Above the
Edwards–Erdős Bound*, [§1, immediately after (1), p. 2](https://arxiv.org/pdf/1112.3506#page=2),
including the correction for the number of components. -/
public theorem exists_bipartite_edwards_erdos_components :
    ∃ H ≤ G, H.IsBipartite ∧
      2 * G.edgeSet.ncard + Nat.card V ≤ 4 * H.edgeSet.ncard + Nat.card G.ConnectedComponent := by
  classical
  let _ := Fintype.ofFinite V
  obtain ⟨A, bound⟩ := G.exists_edwards_erdos_cut_components
  refine ⟨G.between (A : Set V) (A : Set V)ᶜ, between_le,
    between_isBipartite disjoint_compl_right, ?_⟩
  rwa [← G.card_interedges_compl_eq_ncard_between, ← Set.fintypeCard_eq_ncard, G.card_edgeSet,
    Nat.card_eq_fintype_card]

/-- **A large bipartite subgraph from the edge count alone.** Every finite simple graph with
$m$ edges has a spanning bipartite subgraph with at least $m/2+(\sqrt{8m+1}-1)/8$ edges.

Source: C. S. Edwards, *Some Extremal Properties of Bipartite Subgraphs* (1973),
[§24, p. 485](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/S0008414X00050501#page=11). -/
public theorem exists_bipartite_edwards_sqrt :
    ∃ H ≤ G, H.IsBipartite ∧ (G.edgeSet.ncard : ℝ) / 2 +
      (Real.sqrt (8 * G.edgeSet.ncard + 1) - 1) / 8 ≤ H.edgeSet.ncard := by
  classical
  let _ := Fintype.ofFinite V
  obtain ⟨A, bound⟩ := G.exists_edwards_cut_sqrt
  refine ⟨G.between (A : Set V) (A : Set V)ᶜ, between_le,
    between_isBipartite disjoint_compl_right, ?_⟩
  rwa [← G.card_interedges_compl_eq_ncard_between, ← Set.fintypeCard_eq_ncard, G.card_edgeSet]

end SimpleGraph
