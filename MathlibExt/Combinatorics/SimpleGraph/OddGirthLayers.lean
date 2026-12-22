/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Metric
public import MathlibExt.Combinatorics.SimpleGraph.SignedCycleBalance
public import MathlibExt.Combinatorics.SimpleGraph.Circumference
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Tactic

/-!
# Odd girth from breadth-first layers

An edge with both ends at distance `d` from a root gives a closed odd walk of length
`2 * d + 1`, not necessarily a cycle of that length. Conversely an odd closed walk from a
root encounters a same-layer edge whose candidate is no longer than the walk. Requiring
the layer to be reachable prevents the default natural distance zero outside a component
from creating spurious witnesses. Odd cycle lengths are the existing `SimpleGraph.oddCycleLengths`
from the cycle-length library.
-/

@[expose] public section

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- **Odd girth with infinity for bipartite graphs.** Take the extended-natural infimum
of the lengths of all odd simple cycles. In particular triangles count.

Source: Kashaev and Schäfer, [§4.2, p. 6, remark](https://arxiv.org/pdf/2211.01699v2#page=6),
for the infinity convention. -/
noncomputable def oddCycleGirth (G : SimpleGraph V) : ℕ∞ :=
  sInf ((fun n : ℕ => (n : ℕ∞)) '' G.oddCycleLengths)

/-- **Same-layer edge candidates.** For every root and every edge whose endpoints both
lie at finite distance `d` from it, include `2 * d + 1` when the two distances agree.

Source: Kennedy and King, [Lemma 12, p. 9](https://arxiv.org/pdf/1103.6222v2#page=9), for an
opposite vertex and equidistant adjacent endpoints in a restricted odd-cycle setting.
The all-roots criterion for general simple graphs is proved here. -/
def oddLayerCandidates (G : SimpleGraph V) : Set ℕ :=
  {n | ∃ r u v, G.Reachable r u ∧ G.Adj u v ∧ G.dist r u = G.dist r v ∧ 2 * G.dist r u + 1 = n}

/-- **Extract a short odd simple cycle from an odd closed walk.** All of its edges can
be taken from the original walk, and its length does not exceed the walk length.

Source: Kashaev and Schäfer, [§1, p. 3](https://arxiv.org/pdf/2211.01699v2#page=3), for odd
girth and bipartiteness. The support-preserving length bound is proved here. -/
theorem Walk.exists_odd_cycle_le_of_odd {r : V} (p : G.Walk r r) (hp : Odd p.length) :
    ∃ x : V, ∃ c : G.Walk x x, c.IsCycle ∧ Odd c.length ∧ c.length ≤ p.length ∧
      ∀ e ∈ c.edges, e ∈ p.edges := by
  classical
  let H := p.toSubgraph.spanningCoe
  have mem (e : Sym2 V) : e ∈ H.edgeSet ↔ e ∈ p.edges := by
    rw [show H.edgeSet = p.edgeSet by rw [Subgraph.edgeSet_spanningCoe, Walk.edgeSet_toSubgraph]]
    rfl
  let q := p.transfer H (fun e he => (mem e).mpr he)
  have non : ¬H.IsBipartite := by
    intro bip
    have even := isBipartite_iff_forall_walk_even_length.mp bip r q
    rw [show q.length = p.length from p.length_transfer ..] at even
    exact (Nat.not_even_iff_odd.mpr hp) even
  rw [isBipartite_iff_forall_isCycle_even] at non
  push Not at non
  obtain ⟨x,c,hc,ho⟩ := non
  have inc : c.edges.toFinset ⊆ p.edges.toFinset := by
    intro e he
    exact List.mem_toFinset.mpr ((mem e).mp (c.edges_subset_edgeSet (List.mem_toFinset.mp he)))
  have bound := (Finset.card_le_card inc).trans p.edges.toFinset_card_le
  rw [List.toFinset_card_of_nodup hc.isTrail.edges_nodup, Walk.length_edges,
    Walk.length_edges] at bound
  let le := p.toSubgraph.spanningCoe_le
  exact ⟨x, c.mapLe le, hc.mapLe le, by simpa using ho,
    by simpa using bound, fun e he => (mem e).mp (c.edges_subset_edgeSet (by simpa using he))⟩

/-- **One same-layer edge certifies an upper bound, not necessarily equality.** An edge
at distance `d` from a root yields an odd cycle of length at most `2 * d + 1`.

Source: Kennedy and King, [Lemma 12, p. 9](https://arxiv.org/pdf/1103.6222v2#page=9), for the
related two-path construction. The upper bound for arbitrary layer witnesses is proved here. -/
theorem exists_oddCycle_le_of_layer {n : ℕ} (h : n ∈ G.oddLayerCandidates) :
    ∃ m ∈ G.oddCycleLengths, m ≤ n := by
  obtain ⟨r,u,v,ru,uv,eq,rfl⟩ := h
  obtain ⟨p,hp⟩ := ru.exists_walk_length_eq_dist
  obtain ⟨q,hq⟩ := (ru.trans uv.reachable).exists_walk_length_eq_dist
  let w := p.append (.cons uv q.reverse)
  have len : w.length = 2 * G.dist r u + 1 := by simp [w, hp, hq, ← eq]; omega
  obtain ⟨x,c,hc,oc,le,_⟩ := w.exists_odd_cycle_le_of_odd (by rw [len]; exact ⟨_,rfl⟩)
  exact ⟨_, ⟨⟨x,c,hc,rfl⟩,oc⟩, len ▸ le⟩

-- Find a horizontal step. If every consecutive pair is on different levels, distances
-- change by one and the parity of the level follows that of the traversal index.
private theorem horizontal {r : V} (p : G.Walk r r) (odd : Odd p.length) :
    ∃ i < p.length, G.dist r (p.getVert i) = G.dist r (p.getVert (i + 1)) := by
  by_contra! none
  let d := fun i => G.dist r (p.getVert i)
  have parity (i : ℕ) (hi : i ≤ p.length) : d i % 2 = i % 2 := by
    induction i with
    | zero => simp [d]
    | succ i ih =>
      have lt : i < p.length := by omega
      have adj := p.adj_getVert_succ lt
      have uv := adj.reachable.dist_triangle_right r
      have vu := adj.symm.reachable.dist_triangle_right r
      rw [G.dist_eq_one_iff_adj.mpr adj] at uv
      rw [G.dist_eq_one_iff_adj.mpr adj.symm] at vu
      have different := none i lt
      have prev := ih (by omega)
      dsimp only [d] at prev ⊢
      omega
  have last := parity p.length le_rfl
  simp only [d, Walk.getVert_length, dist_self, Nat.zero_mod] at last
  obtain ⟨k,hk⟩ := odd; omega

/-- **Any odd closed walk gives a small candidate at its own root.** A horizontal edge
of the walk has equal endpoint level `d`. The portions before and after that edge each
have length at least `d`, so `2 * d + 1` is no larger than the walk length.

Source: Kashaev and Schäfer, [§4, pp. 8–9](https://arxiv.org/pdf/2211.01699v2#page=9), for a
related layer argument in a restricted graph class. The unrestricted bound is proved here. -/
theorem Walk.exists_same_layer_of_odd {r : V} (p : G.Walk r r) (hp : Odd p.length) :
    ∃ u v, G.Reachable r u ∧ G.Adj u v ∧ G.dist r u = G.dist r v ∧
      2 * G.dist r u + 1 ≤ p.length := by
  obtain ⟨i,lt,eq⟩ := horizontal p hp
  have left := dist_le (p.take i)
  have right := dist_le (p.drop (i + 1))
  rw [p.take_length] at left; rw [p.drop_length, G.dist_comm] at right
  exact ⟨_,_, (p.take i).reachable, p.adj_getVert_succ lt, eq, by omega⟩

/-- **Odd girth is the infimum of the BFS-layer candidates.** Minimize `2 * d + 1` over all
roots and edges internal to their reachable distance layers. An empty candidate set gives
infinity. Neither connectedness nor finiteness is needed for this identity.

Source: Kennedy and King, [Lemma 12, p. 9](https://arxiv.org/pdf/1103.6222v2#page=9), for a
restricted opposite-edge result. The general layer formula is proved here. -/
theorem oddCycleGirth_eq_layer_inf (G : SimpleGraph V) :
    G.oddCycleGirth = sInf ((fun n : ℕ => (n : ℕ∞)) '' G.oddLayerCandidates) := by
  apply le_antisymm
  · apply le_sInf; rintro _ ⟨n,hn,rfl⟩
    obtain ⟨m,hm,le⟩ := exists_oddCycle_le_of_layer hn
    apply le_trans (b := (m : ℕ∞))
      (sInf_le (s := (fun n : ℕ => (n : ℕ∞)) '' G.oddCycleLengths) ⟨m,hm,rfl⟩)
    exact ENat.natCast_le_natCast.mpr le
  · apply le_sInf; rintro _ ⟨_,⟨⟨r,p,_,rfl⟩,hp⟩,rfl⟩
    obtain ⟨u,v,ru,uv,eq,le⟩ := p.exists_same_layer_of_odd hp
    apply le_trans (b := ((2 * G.dist r u + 1 : ℕ) : ℕ∞))
      (sInf_le (s := (fun n : ℕ => (n : ℕ∞)) '' G.oddLayerCandidates)
        ⟨_, ⟨r,u,v,ru,uv,eq,rfl⟩,rfl⟩)
    exact ENat.natCast_le_natCast.mpr le

/-- **Bipartite graphs have no same-layer candidates, and conversely.**
In such graphs odd girth is infinity, not a finite default.

Source: Kashaev and Schäfer, [p. 6, infinity convention](https://arxiv.org/pdf/2211.01699v2#page=6).
The equivalent all-roots layer test is proved here. -/
theorem oddLayerCandidates_eq_empty_iff (G : SimpleGraph V) :
    G.oddLayerCandidates = ∅ ↔ G.IsBipartite := by
  rw [isBipartite_iff_forall_isCycle_even]
  constructor
  · intro empty r p hc
    by_contra no
    obtain ⟨u,v,ru,uv,eq,_⟩ := p.exists_same_layer_of_odd (Nat.not_even_iff_odd.mp no)
    have mem : 2 * G.dist r u + 1 ∈ G.oddLayerCandidates := ⟨r,u,v,ru,uv,eq,rfl⟩
    simp [empty] at mem
  · intro all; apply Set.eq_empty_iff_forall_notMem.mpr; intro n hn
    obtain ⟨_,⟨⟨r,p,hc,rfl⟩,odd⟩,_⟩ := exists_oddCycle_le_of_layer hn
    exact (Nat.not_even_iff_odd.mpr odd) (all r p hc)

private theorem candidate_below_cycle {m : ℕ} (h : m ∈ G.oddCycleLengths) :
    ∃ n ∈ G.oddLayerCandidates, n ≤ m := by
  obtain ⟨⟨r,p,_,rfl⟩,odd⟩ := h
  obtain ⟨u,v,ru,uv,eq,le⟩ := p.exists_same_layer_of_odd odd
  exact ⟨_, ⟨r,u,v,ru,uv,eq,rfl⟩, le⟩

/-- **The BFS candidates and odd cycles have exactly the same least elements.**
The two sets of lengths need not agree away from their minimum.

Source: Kennedy and King, [Lemma 12, p. 9](https://arxiv.org/pdf/1103.6222v2#page=9), for a
related opposite-edge result. The equality of the two least-element predicates is proved here. -/
theorem isLeast_oddLayer_iff {n : ℕ} :
    IsLeast G.oddLayerCandidates n ↔ IsLeast G.oddCycleLengths n := by
  constructor
  · intro h
    have lower {m : ℕ} (hm : m ∈ G.oddCycleLengths) : n ≤ m := by
      obtain ⟨k,hk,le⟩ := candidate_below_cycle hm; exact (h.2 hk).trans le
    obtain ⟨m,hm,le⟩ := exists_oddCycle_le_of_layer h.1
    exact ⟨le_antisymm le (lower hm) ▸ hm, fun _ hm => lower hm⟩
  · intro h
    have lower {m : ℕ} (hm : m ∈ G.oddLayerCandidates) : n ≤ m := by
      obtain ⟨k,hk,le⟩ := exists_oddCycle_le_of_layer hm; exact (h.2 hk).trans le
    obtain ⟨m,hm,le⟩ := candidate_below_cycle h.1
    exact ⟨le_antisymm le (lower hm) ▸ hm, fun _ hm => lower hm⟩

/-- **Infinite odd girth characterizes bipartiteness.** No finite number is substituted
when no odd cycle exists, including for empty graphs and isolated vertices.

Source: Kashaev and Schäfer, [p. 6, remark](https://arxiv.org/pdf/2211.01699v2#page=6), for
the infinite convention on bipartite graphs. -/
theorem oddCycleGirth_eq_top_iff (G : SimpleGraph V) : G.oddCycleGirth = ⊤ ↔ G.IsBipartite := by
  rw [oddCycleGirth_eq_layer_inf, sInf_eq_top, ← oddLayerCandidates_eq_empty_iff]
  constructor
  · intro h; apply Set.eq_empty_iff_forall_notMem.mpr; intro n hn
    exact ENat.natCast_ne_top n (h (n : ℕ∞) ⟨n,hn,rfl⟩)
  · rintro empty _ ⟨n,hn,rfl⟩; simp [empty] at hn

/-- **The edge opposite the root of a shortest odd cycle is exactly at half-length.**
Start a shortest odd cycle of length `2*k+1` at `r`. Its vertices at steps `k` and `k+1`
are adjacent, and both are at graph distance `k` from `r`, not just at distance `k`
along the cycle. No such equality is required of roots off the cycle.

Source: Kennedy and King, [Lemma 12, p. 9](https://arxiv.org/pdf/1103.6222v2#page=9), for a
restricted opposite-edge result. The statement here concerns globally shortest odd cycles. -/
theorem Walk.dist_opposite_of_shortest_odd {r : V} (p : G.Walk r r) {k : ℕ}
    (len : p.length = 2 * k + 1) (least : IsLeast G.oddCycleLengths p.length) :
    G.Adj (p.getVert k) (p.getVert (k + 1)) ∧ G.dist r (p.getVert k) = k ∧
      G.dist r (p.getVert (k + 1)) = k := by
  obtain ⟨i,lt,eq⟩ := horizontal p ⟨k,len⟩
  have left := dist_le (p.take i)
  have right := dist_le (p.drop (i + 1))
  rw [p.take_length] at left; rw [p.drop_length, G.dist_comm] at right
  have lower := (isLeast_oddLayer_iff.mpr least).2 (show 2 * G.dist r (p.getVert i) + 1 ∈
      G.oddLayerCandidates from ⟨r,_,_,(p.take i).reachable,p.adj_getVert_succ lt,eq,rfl⟩)
  obtain rfl : i = k := by omega
  exact ⟨p.adj_getVert_succ lt,by omega,by omega⟩

end SimpleGraph
