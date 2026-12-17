/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.CycleGames
public import MathlibExt.Combinatorics.Matching.EndpointDeletion
import all MathlibExt.Combinatorics.Matching.EndpointDeletion
public import MathlibExt.Combinatorics.Matching.GallaiLemma
public import MathlibExt.GameTheory.SpragueGrundy
public import MathlibExt.Combinatorics.SimpleGraph.KonigMatchingCover

/-!
# Undirected vertex geography and maximum matchings

Isolating the vertex just left is equivalent to removing it: it can never be visited again.
The matching number drops by one or zero upon a single deletion. These two cases alternate
exactly as winning and losing positions do. The drop after *two* deletions tests individual
moves, not just the winner at the start.
-/

namespace MathlibExt.Combinatorics.Matching

open _root_.SimpleGraph Finset GallaiEdmonds
open MetaMathlibExt.SpragueGrundy
open MathlibExt.Combinatorics.SimpleGraph.KonigMatchingCoverWanted (konig_matching_cover_general)

variable {V : Type*} [Finite V] (G : SimpleGraph V)

private abbrev del (v : V) := afterPair G v v

-- Changing the ambient graph does not change the vertices, edges or size of a subgraph
-- whose own adjacency relation is already contained in the new ambient graph.
private def rebase {H : SimpleGraph V} (M : G.Subgraph) (h : M.spanningCoe ≤ H) : H.Subgraph where
  verts := M.verts
  Adj := M.Adj
  adj_sub := fun e => h e
  edge_vert := M.edge_vert
  symm := M.symm

private lemma mono {H : SimpleGraph V} (le : H ≤ G) : matchingNum H ≤ matchingNum G := by
  obtain ⟨m, hm⟩ := exists_maximum_matching H
  let q := rebase H m (m.spanningCoe_le.trans le)
  have ok : q.IsMatching := hm.1
  rw [← hm.ncard_eq_matchingNum]; exact ncard_le_matchingNum ok

omit [Finite V] in
private lemma del_le (v : V) : del G v ≤ G := G.deleteEdges_le _
omit [Finite V] in
private lemma dbl (u v : V) : del (del G u) v = afterPair G u v := by
  ext a b; simp only [del, afterPair_adj]; tauto

private lemma free_iff (v : V) : v ∈ gallaiD G ↔ matchingNum (del G v) = matchingNum G := by
  constructor
  · rintro ⟨m, hm, free⟩
    have le : m.spanningCoe ≤ del G v := by
      intro x y h; change m.Adj x y at h
      have a : v ≠ x := fun e => free (e ▸ h.fst_mem)
      have b : v ≠ y := fun e => free (e ▸ h.snd_mem)
      exact afterPair_adj.mpr ⟨h.adj_sub, a, b, a, b⟩
    have up := ncard_le_matchingNum (M := rebase G m le) (show (rebase G m le).IsMatching from hm.1)
    apply le_antisymm (mono G (del_le G v)); rw [← hm.ncard_eq_matchingNum]; exact up
  · intro eq; obtain ⟨m, hm⟩ := exists_maximum_matching (del G v)
    let p := rebase _ m (m.spanningCoe_le.trans (del_le G v))
    have n : p.edgeSet.ncard = matchingNum G := hm.ncard_eq_matchingNum.trans eq
    refine ⟨p, ⟨hm.1, fun m' ok => n ▸ ncard_le_matchingNum ok⟩, ?_⟩
    intro hv; obtain ⟨w, h, _⟩ := hm.1 hv; exact (afterPair_adj.mp h.adj_sub).2.1 rfl

private lemma plus_le {u v : V} (adj : G.Adj u v) :
    matchingNum (afterPair G u v) + 1 ≤ matchingNum G := by
  obtain ⟨r, hr⟩ := exists_maximum_matching (afterPair G u v)
  simpa only [ncard_putPair, hr.ncard_eq_matchingNum] using
    ncard_le_matchingNum (putPair_isMatching adj hr.1)

-- Remove a matched edge and its endpoints. All other matched partners survive.
private lemma peel {M : G.Subgraph} (hm : M.IsMatching) {u v : V} (edge : M.Adj u v) :
    M.edgeSet.ncard ≤ matchingNum (afterPair G u v) + 1 := by
  classical
  have subset : M.incidenceSet u ⊆ M.incidenceSet v := by
    rintro e he
    have eu := incident_eq hm he
    have uv : s(u, v) ∈ M.incidenceSet u := ⟨Subgraph.mem_edgeSet.mpr edge, Sym2.mem_mk_left ..⟩
    have uv' := incident_eq hm uv
    have same : e = s(u, v) := eu.trans uv'.symm
    exact ⟨he.1, same ▸ Sym2.mem_mk_right ..⟩
  have bound := Set.ncard_le_ncard_sdiff_add_ncard M.edgeSet (M.incidenceSet u ∪ M.incidenceSet v)
  rw [← remainder_edges] at bound
  have left := ncard_le_matchingNum (matching_remainder (a := u) (b := v) hm)
  have right := incident_bound hm v
  rw [Set.union_eq_right.mpr subset] at bound
  exact bound.trans (Nat.add_le_add left right)

/-- **An edge belongs to a maximum matching exactly when its endpoint deletion costs one.**
For a finite undirected simple graph and an edge $uv$, isolating both endpoints reduces the
maximum matching size by one exactly when some maximum matching uses $uv$.

Source: R. Basu, A. E. Holroyd, J. B. Martin and J. Wästlund, *Games on Random Boards*,
[proof of Proposition 4, p. 14](https://arxiv.org/pdf/1505.07485v1#page=14), for removing a
matched first edge. The endpoint equality is stated here in both directions. -/
public theorem exists_maximumMatching_adj_iff_afterPair {u v : V} (h : G.Adj u v) :
    (∃ M : G.Subgraph, IsMaximumMatching G M ∧ M.Adj u v) ↔
      matchingNum G = matchingNum (afterPair G u v) + 1 := by
  constructor
  · rintro ⟨m, hm, edge⟩
    exact le_antisymm (hm.ncard_eq_matchingNum ▸ peel G hm.1 edge) (plus_le G h)
  · intro eq; obtain ⟨r, hr⟩ := exists_maximum_matching (afterPair G u v)
    refine ⟨putPair h r, ⟨putPair_isMatching h hr.1, fun m hm => ?_⟩,
      (putPair_adj h r).mpr (.inl rfl)⟩
    rw [ncard_putPair, hr.ncard_eq_matchingNum, ← eq]; exact ncard_le_matchingNum hm

private lemma pair_le (u v : V) : matchingNum (afterPair G u v) ≤ matchingNum (del G u) := by
  rw [← dbl]; exact mono _ (del_le _ _)

private lemma essential_alt (v : V) : v ∉ gallaiD G ↔ ∃ w, G.Adj v w ∧ w ∈ gallaiD (del G v) := by
  constructor
  · intro essential; obtain ⟨m, hm⟩ := exists_maximum_matching G
    have hv : v ∈ m.verts := by by_contra miss; exact essential ⟨m, hm, miss⟩
    obtain ⟨w, h, _⟩ := hm.1 hv
    have pair := (exists_maximumMatching_adj_iff_afterPair G h.adj_sub).mp ⟨m, hm, h⟩
    have lo := pair_le G v w; have hi := mono G (del_le G v)
    have ne := (free_iff G v).not.mp essential
    refine ⟨w, h.adj_sub,(free_iff _ w).mpr ?_⟩; rw [dbl]; omega
  · rintro ⟨w, adj, hw⟩ hv; have eq := (free_iff _ _).mp hw; rw [dbl] at eq
    have start := (free_iff G v).mp hv; have strictly := plus_le G adj; omega

section Game

variable {U : Type} [Fintype U] [DecidableEq U] (H : SimpleGraph U) (start : U)

/-- **Normal-play undirected vertex geography.**
A token starts at the specified vertex of a finite simple graph. Move along a remaining edge and
isolate the vertex just left. No vertex can be revisited, and a player with no move loses. The
rank is the number of remaining edges; at least the traversed edge disappears on every turn.

Source: Basu, Holroyd, Martin and Wästlund, *Games on Random Boards*,
[§1 and Proposition 4, pp. 1, 6](https://arxiv.org/pdf/1505.07485v1#page=6), for their game Trap. Isolating rather
than removing a vertex preserves its inaccessibility. -/
@[expose] public noncomputable def vertexGeography : ImpartialGame := by
  classical exact {
    Pos := SimpleGraph U × U
    eqDec := inferInstance
    moves := fun (K, v) => (K.neighborFinset v).image (fun w => (afterPair K v v, w))
    rank := fun (K, _) => K.edgeFinset.card
    rank_lt := by
      rintro ⟨K, v⟩ _ hm; obtain ⟨w, hw, rfl⟩ := mem_image.mp hm
      have adj := (K.mem_neighborFinset ..).mp hw
      exact card_lt_card (edgeFinset_strict_mono (lt_of_le_of_ne (del_le K v) (fun eq =>
        (afterPair_adj.mp (show (afterPair K v v).Adj v w by rw [eq]; exact adj)).2.1 rfl)))
    start := (H, start) }

/-- **Legal geography moves on a residual board.**
With an arbitrary finite simple graph and token as starting data, a move from $(K,v)$ to $(J,w)$
is legal exactly when $v,w$ are adjacent in $K$ and $J$ is obtained by isolating $v$. Edges at
$w$ other than $vw$ survive.

Source: Basu, Holroyd, Martin and Wästlund, *Games on Random Boards*,
[proof of Proposition 4, p. 14](https://arxiv.org/pdf/1505.07485v1#page=14), for the
single-move residual game. -/
public theorem vertexGeography_move_iff (K J : SimpleGraph U) (v w : U) :
    (J, w) ∈ (vertexGeography H start).moves (K, v) ↔ J = afterPair K v v ∧ K.Adj v w := by
  classical
  change (J, w) ∈ (K.neighborFinset v).image (fun w => (afterPair K v v, w)) ↔ _
  simp only [Finset.mem_image, Prod.mk.injEq, mem_neighborFinset]; grind

/-- **Maximum-matching criterion for undirected vertex geography.**
Starting at $v$ in a finite simple graph, the player to move loses exactly when some maximum
matching leaves $v$ uncovered, that is, when $v$ belongs to the Gallai–Edmonds set $D$.
Equivalently, the player wins exactly when every maximum matching covers $v$.

Sources:
- A. S. Fraenkel, E. R. Scheinerman and D. Ullman, *Undirected edge geography*, Theorem 1.1,
  as restated for Avoid-A-Cycle by [Gates et al., Theorem 2.8, p. 6](https://math.colgate.edu/~integers/yg4/yg4.pdf#page=6).
- R. Basu, A. E. Holroyd, J. B. Martin and J. Wästlund, [*Games on Random Boards*, Proposition 4 and proof, pp. 6, 14](https://arxiv.org/pdf/1505.07485v1#page=6), for connected finite Trap boards.
- A. Frieze, [*Geography*, §1, Theorem 1, p. 1](https://www.math.cmu.edu/~af1p/Teaching/Combinatorics/F03/Class32.pdf), for the matching-coverage criterion without connectedness. -/
public theorem vertexGeography_losing_iff (K : SimpleGraph U) (v : U) :
    IsP (vertexGeography H start) (K, v) ↔ v ∈ gallaiD K := by
  classical
  let g := vertexGeography H start
  have classify (p : g.Pos) : IsP g p ↔ p.2 ∈ gallaiD p.1 := by
    induction p using (wfRel g).induction with
    | h p ih =>
      obtain ⟨K, u⟩ := p; rw [isP_iff g (K, u)]; constructor
      · intro lose; by_contra essential
        obtain ⟨w, adj, free⟩ := (essential_alt K u).mp essential
        have mem := (vertexGeography_move_iff H start K (del K u) u w).mpr ⟨rfl, adj⟩
        exact lose _ mem ((ih _ mem).mpr free)
      · rintro free ⟨J, w⟩ mem l
        obtain ⟨rfl, adj⟩ := (vertexGeography_move_iff H start K J u w).mp mem
        exact (essential_alt K u).mpr ⟨w, adj,(ih _ mem).mp l⟩ free
  exact classify (K, v)


omit [Fintype U] [DecidableEq U] in
private lemma loss_one [Finite U] (K : SimpleGraph U) (v : U) (h : v ∉ gallaiD K) :
    matchingNum K = matchingNum (del K v) + 1 := by
  obtain ⟨M, hm⟩ := exists_maximum_matching K
  have hv : v ∈ M.verts := by by_contra miss; exact h ⟨M, hm, miss⟩
  obtain ⟨k, edge, _⟩ := hm.1 hv
  have pair := (exists_maximumMatching_adj_iff_afterPair K edge.adj_sub).mp ⟨M, hm, edge⟩
  have lo := pair_le K v k; have hi := mono K (del_le K v); have ne := (free_iff K v).not.mp h
  omega

/-- **Winning geography moves are exactly the admissible matching edges at a winning vertex.**
In any residual position of finite undirected vertex geography, a legal move $v\to w$ leaves a
losing position if and only if every maximum matching covers $v$ and some maximum matching uses
$vw$. Numerically, deleting $v$ must cost one match and additionally deleting $w$ must cost
none. From a losing start no neighbor passes the test.

Source: R. Basu, A. E. Holroyd, J. B. Martin and J. Wästlund, *Games on Random Boards*,
[Proposition 4 and proof, pp. 6, 14](https://arxiv.org/pdf/1505.07485v1#page=14), for the winning move along any maximum matching at a winning start, and the absence of such
moves at a losing start. The converse for an individual edge and the two deletion tests are
deduced here. -/
public theorem vertexGeography_winning_move_iff (K : SimpleGraph U) {v w : U} (adj : K.Adj v w) :
    let g := vertexGeography H start
    let q := (afterPair K v v, w)
    q ∈ g.moves (K, v) ∧
    (IsP g q ↔ (¬IsP g (K, v)) ∧ ∃ M : K.Subgraph, IsMaximumMatching K M ∧ M.Adj v w) ∧
    (IsP g q ↔ matchingNum K = matchingNum (afterPair K v v) + 1 ∧
      matchingNum (afterPair K v w) = matchingNum (afterPair K v v)) := by
  refine ⟨(vertexGeography_move_iff ..).mpr ⟨rfl, adj⟩, ?_, ?_⟩
  · rw [vertexGeography_losing_iff, vertexGeography_losing_iff,
      exists_maximumMatching_adj_iff_afterPair K adj]
    constructor
    · intro free; have win := (essential_alt K v).mpr ⟨w, adj, free⟩
      have eq := (free_iff _ _).mp free; rw [dbl] at eq
      exact ⟨win, eq ▸ loss_one K v win⟩
    · rintro ⟨win, edge⟩; apply (free_iff _ _).mpr; rw [dbl]
      have rank := loss_one K v win; dsimp only [del] at rank ⊢; omega
  · rw [vertexGeography_losing_iff]; constructor
    · intro free; have eq := (free_iff _ _).mp free; rw [dbl] at eq
      exact ⟨loss_one K v ((essential_alt K v).mpr ⟨w, adj, free⟩), eq⟩
    · rintro ⟨_, eq⟩; apply (free_iff _ _).mpr; rwa [dbl]

/-- **Perfect matchings characterize graphs with no losing start.**
In a finite undirected simple graph every starting vertex is winning for the first player in
vertex geography if and only if the graph has a perfect matching. This includes the empty graph
vacuously.

Source: Basu, Holroyd, Martin and Wästlund, *Games on Random Boards*,
[Proposition 4 and proof, pp. 6, 14](https://arxiv.org/pdf/1505.07485v1#page=6), for maximum-matching coverage.
This all-start formulation is its finite counting consequence. -/
public theorem vertexGeography_all_winning_iff_perfect :
    (∀ v : U, ¬IsP (vertexGeography H v) (H, v)) ↔ ∃ M : H.Subgraph, M.IsPerfectMatching := by
  constructor
  · intro all; obtain ⟨M, hm⟩ := exists_maximum_matching H; refine ⟨M, hm.1, fun v => ?_⟩
    by_contra miss; exact all v ((vertexGeography_losing_iff H v H v).mpr ⟨M, hm, miss⟩)
  · rintro ⟨p, hp⟩ v lose; obtain ⟨M, hm, miss⟩ := (vertexGeography_losing_iff H v H v).mp lose
    have le := hm.le_ncard hp.1
    have count := matching_verts_ncard_eq H hp.1; rw [hp.2.verts_eq_univ, Set.ncard_univ] at count
    have strict : M.verts ⊂ Set.univ :=
      Set.ssubset_univ_iff.mpr (fun eq => miss (eq ▸ Set.mem_univ v))
    have lt := Set.ncard_lt_ncard strict
    rw [matching_verts_ncard_eq H hm.1, Set.ncard_univ] at lt; omega

omit [Fintype U] [DecidableEq U] in
private lemma subnum [Finite U] (K : SimpleGraph U) (v : U) :
    matchingNum (K.induce {v}ᶜ) = matchingNum (del K v) := by
  classical
  let s : Set U := {v}ᶜ
  let e : K.induce s →g del K v := ⟨Subtype.val, fun {x y} h => afterPair_adj.mpr
    ⟨h, Ne.symm x.prop, Ne.symm y.prop, Ne.symm x.prop, Ne.symm y.prop⟩⟩
  have inj : Function.Injective e := Subtype.val_injective
  apply le_antisymm
  · obtain ⟨M, hm⟩ := exists_maximum_matching (K.induce s)
    have h := ncard_le_matchingNum (hm.1.map e inj)
    rw [Subgraph.edgeSet_map, Set.ncard_image_of_injective _ (Sym2.map.injective inj),
      hm.ncard_eq_matchingNum] at h
    exact h
  · obtain ⟨M, hm⟩ := exists_maximum_matching (del K v)
    have inside {x : U} (hx : x ∈ M.verts) : x ∈ s := by
      obtain ⟨y, h, _⟩ := hm.1 hx; exact Ne.symm (afterPair_adj.mp h.adj_sub).2.1
    let m := M.comap e
    have ok : m.IsMatching := by
      intro x hx; obtain ⟨y, h, uniq⟩ := hm.1 hx
      refine ⟨⟨y, inside h.snd_mem⟩, ⟨(afterPair_adj.mp h.adj_sub).1, h⟩,
        fun k hk => Subtype.ext (uniq k.val hk.2)⟩
    have same : m.verts.ncard = M.verts.ncard := by
      rw [← Set.ncard_image_of_injective m.verts (Subtype.val_injective (p := (· ∈ s)))]
      congr 1; ext x; constructor
      · rintro ⟨y, hy, rfl⟩; exact hy
      · intro hx; exact ⟨⟨x, inside hx⟩, hx, rfl⟩
    rw [matching_verts_ncard_eq _ ok, matching_verts_ncard_eq _ hm.1] at same
    have le := ncard_le_matchingNum ok; rw [← hm.ncard_eq_matchingNum]
    change _ ≤ matchingNum (K.induce s); omega

/-- **Factor-critical connected graphs are exactly the all-losing geography boards.**
On a finite nonempty connected undirected simple graph every starting vertex loses precisely
when deleting each vertex leaves a graph with a perfect matching. This includes the one-vertex
case.

Source: Basu, Holroyd, Martin and Wästlund, *Games on Random Boards*, [Proposition 4, p. 6](https://arxiv.org/pdf/1505.07485v1#page=6),
for the game criterion. The factor-critical characterization is deduced here using Gallai's
factor-criticality lemma. -/
public theorem vertexGeography_all_losing_iff_factorCritical (conn : H.Connected) :
    (∀ v : U, IsP (vertexGeography H v) (H, v)) ↔ IsFactorCritical H := by
  classical
  constructor
  · intro all; refine (factorCritical_of_matchingNum_delete_eq H conn (fun v => ?_)).1
    rw [subnum]; exact (free_iff H v).mp ((vertexGeography_losing_iff H v H v).mp (all v))
  · intro fc v
    have nonempty := conn.nonempty; have odd := fc.odd_card
    obtain ⟨p, hp⟩ := fc v
    have count := matching_verts_ncard_eq _ hp.1; rw [hp.2.verts_eq_univ, Set.ncard_univ] at count
    have card : Nat.card (↥({v}ᶜ : Set U)) = Nat.card U - 1 := by
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      change Fintype.card {x : U // ¬x = v} = _; rw [Fintype.card_subtype_compl]; simp
    rw [card] at count
    obtain ⟨M, hm⟩ := exists_maximum_matching H; have top := matching_exposed_add H hm.1
    rw [hm.ncard_eq_matchingNum] at top
    have le := ncard_le_matchingNum hp.1; rw [subnum] at le
    apply (vertexGeography_losing_iff H v H v).mpr; apply (free_iff H v).mpr
    apply le_antisymm (mono H (del_le H v)); obtain ⟨k, hk⟩ := odd; omega


/-- **Single-deletion matching-number test for vertex geography.**
In any residual board $K$ of a finite undirected game, losing means that removing the token
vertex leaves the matching number unchanged. Winning means the matching number decreases by
exactly one. Both tests here use the actual induced graph on the remaining vertex type.

Source: Basu, Holroyd, Martin and Wästlund, *Games on Random Boards*,
[proof of Proposition 4, p. 14](https://arxiv.org/pdf/1505.07485v1#page=14), comparing maximum matchings before and
after deleting the starting vertex. -/
public theorem vertexGeography_deletion_test (K : SimpleGraph U) (v : U) :
    (IsP (vertexGeography H start) (K, v) ↔ matchingNum (K.induce {v}ᶜ) = matchingNum K) ∧
    (¬IsP (vertexGeography H start) (K, v) ↔ matchingNum K = matchingNum (K.induce {v}ᶜ) + 1) := by
  rw [vertexGeography_losing_iff, subnum]; refine ⟨free_iff K v, ⟨loss_one K v, ?_⟩⟩
  intro rank free; have eq := (free_iff K v).mp free; omega

omit [Fintype U] [DecidableEq U] in
private lemma cover_lower [Finite U] (K : SimpleGraph U) (c : Set U) (cover : K.IsVertexCover c) :
    matchingNum K ≤ c.ncard := by
  classical
  obtain ⟨M, hm⟩ := exists_maximum_matching K
  let _ := Fintype.ofFinite U
  have endpt (e : M.edgeSet) : ∃ i : M.verts, i.val ∈ c ∧ hm.1.toEdge i = e := by
    obtain ⟨⟨u, v⟩, h⟩ := e; change M.Adj u v at h
    rcases cover h.adj_sub with hu | hv
    · exact ⟨⟨u, h.fst_mem⟩, hu, hm.1.toEdge_eq_of_adj h⟩
    · exact ⟨⟨v, h.snd_mem⟩, hv,
        (hm.1.toEdge_eq_toEdge_of_adj h).symm.trans (hm.1.toEdge_eq_of_adj h)⟩
  choose f fc hit using endpt
  let map (e : M.edgeSet) : c := ⟨(f e).val, fc e⟩
  have inj : Function.Injective map := fun i j eq => (hit i).symm.trans ((congrArg hm.1.toEdge
    (Subtype.ext (congrArg (Subtype.val : c → U) eq))).trans (hit j))
  rw [← hm.ncard_eq_matchingNum, Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card']
  simpa using Fintype.card_le_of_injective map inj

omit [Fintype U] [DecidableEq U] in
private lemma cover_eq [Finite U] (K : SimpleGraph U) (bip : K.IsBipartite) :
    ∃ c : Set U, K.IsVertexCover c ∧ c.ncard = matchingNum K := by
  obtain ⟨M, c, hm, hc, eq⟩ := konig_matching_cover_general K bip
  exact ⟨c, hc, le_antisymm (eq ▸ ncard_le_matchingNum hm) (cover_lower K c hc)⟩

-- A minimum cover containing the token is equivalent to a maximum independent
-- set avoiding it. Keeping the size certificate makes deletion transparent.
omit [Fintype U] [DecidableEq U] in
private lemma indep_cover [Finite U] (K : SimpleGraph U) (bip : K.IsBipartite) (v : U) :
    (∃ s : Finset U, K.IsMaximumIndepSet s ∧ v ∉ s) ↔
      ∃ c : Set U, K.IsVertexCover c ∧ v ∈ c ∧ c.ncard = matchingNum K := by
  classical
  let _ := Fintype.ofFinite U
  obtain ⟨d, hd, dsize⟩ := cover_eq K bip
  constructor
  · rintro ⟨s, hs, vm⟩
    let c := (s : Set U)ᶜ
    have cover : K.IsVertexCover c := isVertexCover_compl.mpr hs.isIndepSet
    have ind : K.IsIndepSet (↑dᶜ.toFinset : Set U) := by
      simpa using isIndepSet_compl_iff_isVertexCover.mpr hd
    have bound := hs.maximum _ ind
    have sizes : dᶜ.toFinset.card = dᶜ.ncard := (Set.ncard_eq_toFinset_card' ..).symm
    rw [sizes] at bound
    have cd := Set.ncard_add_ncard_compl (s : Set U); rw [Set.ncard_coe_finset] at cd
    have dd := Set.ncard_add_ncard_compl d
    refine ⟨c, cover, vm, le_antisymm ?_ (cover_lower K c cover)⟩
    change _ ≤ matchingNum K; dsimp only [c]; omega
  · rintro ⟨c, cover, mem, size⟩; let s := cᶜ.toFinset
    have ind : K.IsIndepSet (s : Set U) := by
      simpa [s] using isIndepSet_compl_iff_isVertexCover.mpr cover
    refine ⟨s, ⟨ind, fun t ht => ?_⟩, by simpa [s] using mem⟩
    have lower := cover_lower K (t : Set U)ᶜ (isVertexCover_compl.mpr ht)
    have td := Set.ncard_add_ncard_compl (t : Set U); rw [Set.ncard_coe_finset] at td
    have cd := Set.ncard_add_ncard_compl c
    change t.card ≤ cᶜ.toFinset.card; rw [← Set.ncard_eq_toFinset_card']; omega

/-- **Independent-set dual test on bipartite geography boards.**
For a finite bipartite undirected simple graph, a starting vertex loses exactly when it belongs
to every maximum-cardinality independent set. Equivalently, the player can win exactly when at
least one maximum independent set omits that vertex.

Source: Basu, Holroyd, Martin and Wästlund, *Games on Random Boards*,
[observation following Propositions 4–5, p. 7](https://arxiv.org/pdf/1505.07485v1#page=7), relating bipartite Trap,
maximum matchings and maximum independent sets via Kőnig's theorem. -/
public theorem vertexGeography_bipartite_iff (bip : H.IsBipartite) (v : U) :
    IsP (vertexGeography H start) (H, v) ↔ ∀ s : Finset U, H.IsMaximumIndepSet s → v ∈ s := by
  classical
  rw [vertexGeography_losing_iff]; apply not_iff_not.mp
  simp only [not_forall, exists_prop]; rw [indep_cover H bip v]
  constructor
  · intro win; obtain ⟨c, cover, size⟩ := cover_eq (del H v) (Colorable.mono_left (del_le H v) bip)
    have rank := loss_one H v win
    have legal : H.IsVertexCover (insert v c) := by
      intro a b e; by_cases va : v = a
      · exact .inl (Set.mem_insert_iff.mpr (.inl va.symm))
      by_cases vb : v = b
      · exact .inr (Set.mem_insert_iff.mpr (.inl vb.symm))
      exact (cover (afterPair_adj.mpr ⟨e, va, vb, va, vb⟩)).imp
        (Set.mem_insert_of_mem _) (Set.mem_insert_of_mem _)
    refine ⟨_, legal, Set.mem_insert .., le_antisymm ?_ (cover_lower H _ legal)⟩
    have := Set.ncard_insert_le v c; omega
  · rintro ⟨c, hc, hv, size⟩ free
    have cover : (del H v).IsVertexCover (c \ {v}) := by
      intro a b h; obtain ⟨e, va, vb, _⟩ := afterPair_adj.mp h
      exact (hc e).imp (fun mem => ⟨mem, Ne.symm va⟩) (fun mem => ⟨mem, Ne.symm vb⟩)
    have lower := cover_lower _ _ cover; have eq := (free_iff H v).mp free
    have := Set.ncard_sdiff_singleton_add_one hv; omega

end Game

-- The residual board keeps the current vertex and all unvisited vertices. A move to a
-- previously visited vertex loses immediately in Avoid-A-Cycle, so cannot witness a win.
private theorem aac_free {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (S : Finset V) (prev : Option V) (c : V) (K : SimpleGraph V) (hc : c ∈ S)
    (hp : ∀ x, prev = some x → x ∈ S)
    (board : ∀ x y, K.Adj x y ↔ G.Adj x y ∧ (x ∉ S ∨ x = c) ∧ (y ∉ S ∨ y = c)) :
    MetaMathlibExt.avoidACycleWins G S prev c ↔ c ∉ gallaiD K := by
  classical
  rw [MetaMathlibExt.avoidACycleWins_iff, essential_alt]
  apply exists_congr; intro w
  by_cases fresh : w ∉ S
  · have prior : prev ≠ some w := fun h => fresh (hp w h)
    have residual : ∀ x y, (del K c).Adj x y ↔ G.Adj x y ∧
        (x ∉ insert w S ∨ x = w) ∧ (y ∉ insert w S ∨ y = w) := by
      intro x y
      rw [del, afterPair_adj, board]
      simp only [Finset.mem_insert, not_or]
      constructor
      · rintro ⟨⟨edge, hx, hy⟩, cx, cy, _, _⟩
        refine ⟨edge, ?_, ?_⟩
        · by_cases xw : x = w
          · exact Or.inr xw
          · exact Or.inl ⟨xw, hx.resolve_right cx.symm⟩
        · by_cases yw : y = w
          · exact Or.inr yw
          · exact Or.inl ⟨yw, hy.resolve_right cy.symm⟩
      · rintro ⟨edge, hx, hy⟩
        have ax : x ∉ S := hx.elim And.right (fun e => e ▸ fresh)
        have ay : y ∉ S := hy.elim And.right (fun e => e ▸ fresh)
        have cx : c ≠ x := fun e => ax (e ▸ hc)
        have cy : c ≠ y := fun e => ay (e ▸ hc)
        exact ⟨⟨edge, Or.inl ax, Or.inl ay⟩, cx, cy, cx, cy⟩
    have next := aac_free G (insert w S) (some c) w (del K c) (mem_insert_self ..)
      (fun x h => Option.some.inj h ▸ mem_insert_of_mem hc) residual
    simp [board, fresh, prior, next]
  · have notAdj : ¬ K.Adj c w := fun h => h.ne (((board c w).mp h).2.2.resolve_left fresh).symm
    simp [fresh, notAdj]
termination_by Fintype.card V - S.card
decreasing_by
  have more := Finset.card_le_univ (insert w S)
  rw [Finset.card_insert_of_notMem fresh] at more ⊢
  omega

end MathlibExt.Combinatorics.Matching

namespace MetaMathlibExt

open MathlibExt.Combinatorics.Matching MathlibExt.Combinatorics.Matching.GallaiEdmonds

/-- Player 1 wins `AAC(G, v)` on a finite simple graph iff every maximum matching of `G`
saturates `v` (the undirected vertex geography theorem of Fraenkel, Scheinerman and Ullman,
quoted as Theorem 1.1 of the paper's reference [5]).

Source: Zachary Gates, Drake Hayes, Robert Kelvey, Will Lillis, and Minh Phan,
*Cycle Games on Graphs*, INTEGERS 24 (2024), Article G4, Theorem 2.8
(`integers-2024-G4-thm-2-8`). -/
public theorem avoidACycleWins_iff_forall_isMaximumMatching {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) (v : V) :
    avoidACycleWins G {v} none v ↔
      ∀ M : G.Subgraph,
        MathlibExt.Combinatorics.Matching.IsMaximumMatching G M → v ∈ M.verts := by
  have h := aac_free G {v} none v G (Finset.mem_singleton_self v) (by simp) (by simp; tauto)
  simpa [gallaiD] using h

end MetaMathlibExt
