/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
public import Mathlib.Combinatorics.SimpleGraph.Walk.Maps
public import Mathlib.Combinatorics.SimpleGraph.Walk.Traversal
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.ENat.BigOperators

/-!
# Bridges, first steps of shortest walks, and deleting an edge

Three facts about distances in a connected simple graph $G$:

* a connected graph on $n$ vertices has at most $n - 1$ bridges
  (`SimpleGraph.Connected.ncard_isBridge_add_one_le`);
* every vertex $u$ has a choice of first steps: a map sending each vertex $w \ne u$ to a neighbor
  of $u$ one step closer to $w$ (`SimpleGraph.Connected.exists_adj_dist_add_one`);
* deleting an edge $uv$ that is not a bridge, from a graph whose distances are at most $d$, raises
  the distance from $u$ by at most $2d$, and only at the vertices whose chosen first step from
  $u$ is $v$ (`SimpleGraph.sum_edist_deleteEdges_le`).

The other declarations are private lemmas: a shortest walk from a vertex closer to the target
avoids the farther vertex, and the distance from $u$ to $v$ after deleting $uv$.

## Implementation notes

Distances are `SimpleGraph.edist` in `ℕ∞` and `SimpleGraph.dist` in `ℕ`. The bound on the
distance from $u$ to $v$ after deleting $uv$ follows a walk from $u$ to $v$ that avoids the
edge, up to its first vertex whose chosen first step is $v$.

## References

* É. Tardos and T. Wexler, "Network Formation Games and the Potential Function Method", in
  N. Nisan, T. Roughgarden, É. Tardos and V. V. Vazirani (eds.), *Algorithmic Game Theory*,
  Cambridge University Press (2007), Chapter 19 (published version, not read); read as posted by
  É. Tardos, with its numbering: Section 19.2.3, the proof of Lemma 19.4.
-/

@[expose] public section

namespace SimpleGraph

open Finset

variable {V : Type*} {G : SimpleGraph V}

/-- **A connected graph has at most $n - 1$ bridges.** In a connected simple graph on a finite
set of $n$ vertices, at most $n - 1$ edges are bridges.

Source: derived here, for the count of cut edges in the proof of Lemma 19.4 of É. Tardos and
T. Wexler, "Network Formation Games and the Potential Function Method", in N. Nisan,
T. Roughgarden, É. Tardos and V. V. Vazirani (eds.), *Algorithmic Game Theory*, Cambridge
University Press (2007), Chapter 19 (published version, not read), read as posted by É. Tardos,
with its numbering: Section 19.2.3. -/
theorem Connected.ncard_isBridge_add_one_le [Finite V] (hG : G.Connected) :
    {e | e ∈ G.edgeSet ∧ G.IsBridge e}.ncard + 1 ≤ Nat.card V := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨T, hle, hT⟩ := hG.exists_isTree_le
  have hsub : {e | e ∈ G.edgeSet ∧ G.IsBridge e} ⊆ (T.edgeFinset : Set (Sym2 V)) := by
    intro e he
    obtain ⟨-, hbr⟩ := he
    induction e using Sym2.ind with
    | h u v =>
      rw [coe_edgeFinset, mem_edgeSet]
      by_contra hT'
      rw [isBridge_iff] at hbr
      apply hbr
      refine (hT.1.preconnected u v).mono fun x y hxy => ?_
      rw [deleteEdges_adj, Set.mem_singleton_iff]
      refine ⟨hle hxy, fun h => hT' ?_⟩
      rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hxy
      · exact hxy.symm
  calc {e | e ∈ G.edgeSet ∧ G.IsBridge e}.ncard + 1
      ≤ (T.edgeFinset : Set (Sym2 V)).ncard + 1 := by
        gcongr
        exact (T.edgeFinset.finite_toSet).subset le_rfl
    _ = T.edgeFinset.card + 1 := by rw [Set.ncard_coe_finset]
    _ = Nat.card V := by rw [hT.card_edgeFinset, Nat.card_eq_fintype_card]

/-- **First steps of shortest walks.** In a connected simple graph, every vertex $u$ has a map
$f$ sending each vertex $w \ne u$ to a neighbor $f(w)$ of $u$ with $d(f(w), w) + 1 = d(u, w)$,
where $d$ is the graph distance. -/
theorem Connected.exists_adj_dist_add_one (hG : G.Connected) (u : V) :
    ∃ f : V → V, ∀ w, w ≠ u → G.Adj u (f w) ∧ G.dist (f w) w + 1 = G.dist u w := by
  have key : ∀ w, ∃ x, w ≠ u → G.Adj u x ∧ G.dist x w + 1 = G.dist u w := by
    intro w
    by_cases hw : w = u
    · exact ⟨u, fun h => (h hw).elim⟩
    · obtain ⟨p, -, hlen⟩ := hG.exists_path_of_dist u w
      have hnil : ¬ p.Nil := fun h => hw h.eq.symm
      refine ⟨p.snd, fun _ => ⟨p.adj_snd hnil, ?_⟩⟩
      have h1 : G.dist p.snd w ≤ p.tail.length := dist_le _
      have h2 := p.length_tail_add_one hnil
      have h3 : G.dist u w ≤ G.dist u p.snd + G.dist p.snd w := hG.dist_triangle
      rw [dist_eq_one_iff_adj.mpr (p.adj_snd hnil)] at h3
      omega
  choose f hf using key
  exact ⟨f, hf⟩

/-- A shortest walk from a vertex closer to the target avoids the farther vertex, so deleting an
edge at the farther vertex keeps the distance. -/
private theorem edist_deleteEdges_le_dist_of_dist_lt {v w : V} (u x : V) (hvw : G.Reachable v w)
    (h : G.dist v w < G.dist u w) : (G.deleteEdges {s(u, x)}).edist v w ≤ G.dist v w := by
  classical
  obtain ⟨p, -, hlen⟩ := hvw.exists_path_of_dist
  have hu : u ∉ p.support := by
    intro hu
    have h1 : G.dist u w ≤ (p.dropUntil u hu).length := dist_le _
    have h2 := p.length_dropUntil_le_length hu
    omega
  have he : s(u, x) ∉ p.edges := fun he => hu (p.fst_mem_support_of_mem_edges he)
  calc (G.deleteEdges {s(u, x)}).edist v w ≤ (p.toDeleteEdge s(u, x) he).length := edist_le _
    _ = G.dist v w := by rw [Walk.length_transfer, hlen]

variable {f : V → V} {u v : V}

-- For a vertex whose chosen first step is not `v`, deleting `uv` keeps its distance from `u`.
private theorem edist_deleteEdges_le_of_ne (hG : G.Connected)
    (hf : ∀ w, w ≠ u → G.Adj u (f w) ∧ G.dist (f w) w + 1 = G.dist u w) {w : V} (hw : w ≠ u)
    (hfw : f w ≠ v) : (G.deleteEdges {s(u, v)}).edist u w ≤ G.dist u w := by
  obtain ⟨hadj, hd⟩ := hf w hw
  have h1 : (G.deleteEdges {s(u, v)}).Adj u (f w) := by
    rw [deleteEdges_adj, Set.mem_singleton_iff]
    refine ⟨hadj, fun h => ?_⟩
    rcases Sym2.eq_iff.mp h with ⟨-, h⟩ | ⟨-, h⟩
    · exact hfw h
    · exact hadj.ne h.symm
  have h2 := edist_deleteEdges_le_dist_of_dist_lt u v (hG.preconnected (f w) w) (by omega)
  calc (G.deleteEdges {s(u, v)}).edist u w
      ≤ (G.deleteEdges {s(u, v)}).edist u (f w) + (G.deleteEdges {s(u, v)}).edist (f w) w :=
        SimpleGraph.edist_triangle
    _ ≤ 1 + G.dist (f w) w := add_le_add (edist_eq_one_iff_adj.mpr h1).le h2
    _ = G.dist u w := by rw [← hd, add_comm]; push_cast; rfl

-- The chosen first step towards a neighbor `v` of `u` is `v` itself.
private theorem firstStep_self (hG : G.Connected)
    (hf : ∀ w, w ≠ u → G.Adj u (f w) ∧ G.dist (f w) w + 1 = G.dist u w) (huv : G.Adj u v) :
    f v = v := by
  obtain ⟨-, hd⟩ := hf v huv.ne'
  rw [dist_eq_one_iff_adj.mpr huv] at hd
  exact hG.dist_eq_zero_iff.mp (by omega)

-- After deleting a non-bridge edge `uv`, the distance from `u` to `v` is at most `2d`.
private theorem edist_deleteEdges_self_le (hG : G.Connected) {d : ℕ}
    (hd : ∀ x y, G.edist x y ≤ d) (huv : G.Adj u v) (hnb : ¬ G.IsBridge s(u, v))
    (hf : ∀ w, w ≠ u → G.Adj u (f w) ∧ G.dist (f w) w + 1 = G.dist u w) :
    (G.deleteEdges {s(u, v)}).edist u v ≤ 2 * d := by
  have hdist : ∀ x y, G.dist x y ≤ d := fun x y => by
    have := hd x y
    rw [← (hG.preconnected x y).coe_dist_eq_edist] at this
    exact_mod_cast this
  rw [isBridge_iff, not_not] at hnb
  obtain ⟨p⟩ := hnb
  have hfv := firstStep_self hG hf huv
  obtain ⟨dt, -, ha, hb⟩ := p.exists_boundary_dart {x | x = u ∨ f x ≠ v} (Or.inl rfl)
    (by simp [hfv, huv.ne'])
  simp only [Set.mem_ofPred_eq, not_or, not_not] at ha hb
  obtain ⟨hbu, hfb⟩ := hb
  set a := dt.fst
  set b := dt.snd
  have hA : (G.deleteEdges {s(u, v)}).edist u a ≤ d := by
    by_cases hau : a = u
    · rw [hau, edist_self]
      exact bot_le
    · have hfa : f a ≠ v := ha.resolve_left hau
      exact (edist_deleteEdges_le_of_ne hG hf hau hfa).trans (by exact_mod_cast hdist u a)
  obtain ⟨-, hdb⟩ := hf b hbu
  rw [hfb] at hdb
  have hB : (G.deleteEdges {s(u, v)}).edist b v ≤ G.dist v b := by
    rw [edist_comm]
    exact edist_deleteEdges_le_dist_of_dist_lt u v (hG.preconnected v b) (by omega)
  have hub := hdist u b
  calc (G.deleteEdges {s(u, v)}).edist u v
      ≤ (G.deleteEdges {s(u, v)}).edist u a + (G.deleteEdges {s(u, v)}).edist a v :=
        SimpleGraph.edist_triangle
    _ ≤ (G.deleteEdges {s(u, v)}).edist u a +
        ((G.deleteEdges {s(u, v)}).edist a b + (G.deleteEdges {s(u, v)}).edist b v) := by
        gcongr
        exact SimpleGraph.edist_triangle
    _ ≤ d + (1 + G.dist v b) := by
        gcongr
        exact (edist_eq_one_iff_adj.mpr dt.adj).le
    _ ≤ 2 * d := by
        have : d + (1 + G.dist v b) ≤ 2 * d := by omega
        exact_mod_cast this

/-- **Deleting an edge that is not a bridge.** Let $G$ be a connected simple graph on a finite
vertex set whose distances are all at most $d$, let $uv$ be an edge of $G$ that is not a bridge,
and let $f$ send each vertex $w \ne u$ to a neighbor $f(w)$ of $u$ with
$d(f(w), w) + 1 = d(u, w)$. Deleting the edge $uv$ raises the sum of the distances from $u$ by at
most $2d$ times the number of vertices $w \ne u$ with $f(w) = v$.

Source: derived here, for the bound on the distance from $u$ to $v$ after deleting the edge in
the proof of Lemma 19.4 of É. Tardos and T. Wexler, "Network Formation Games and the Potential
Function Method", in N. Nisan, T. Roughgarden, É. Tardos and V. V. Vazirani (eds.),
*Algorithmic Game Theory*, Cambridge University Press (2007), Chapter 19 (published version, not
read), read as posted by É. Tardos, with its numbering: Section 19.2.3. -/
theorem sum_edist_deleteEdges_le [Fintype V] [DecidableEq V] (hG : G.Connected) {d : ℕ}
    (hd : ∀ x y, G.edist x y ≤ d) (huv : G.Adj u v) (hnb : ¬ G.IsBridge s(u, v))
    (hf : ∀ w, w ≠ u → G.Adj u (f w) ∧ G.dist (f w) w + 1 = G.dist u w) :
    ∑ w, (G.deleteEdges {s(u, v)}).edist u w ≤
      ∑ w, G.edist u w + 2 * d * (univ.filter fun w => w ≠ u ∧ f w = v).card := by
  have hper : ∀ w, (G.deleteEdges {s(u, v)}).edist u w ≤
      G.edist u w + if w ≠ u ∧ f w = v then (2 * d : ℕ∞) else 0 := by
    intro w
    by_cases hwu : w = u
    · rw [hwu, edist_self]
      exact bot_le
    · obtain ⟨-, hdw⟩ := hf w hwu
      by_cases hfw : f w = v
      · simp only [ne_eq, hwu, not_false_eq_true, hfw, and_self, ↓reduceIte]
        rw [hfw] at hdw
        have h1 := edist_deleteEdges_self_le hG hd huv hnb hf
        have h2 : (G.deleteEdges {s(u, v)}).edist v w ≤ G.dist v w :=
          edist_deleteEdges_le_dist_of_dist_lt u v (hG.preconnected v w) (by omega)
        have h3 : (G.dist v w : ℕ∞) ≤ G.edist u w := by
          rw [← (hG.preconnected u w).coe_dist_eq_edist]
          exact_mod_cast (by omega : G.dist v w ≤ G.dist u w)
        calc (G.deleteEdges {s(u, v)}).edist u w
            ≤ (G.deleteEdges {s(u, v)}).edist u v + (G.deleteEdges {s(u, v)}).edist v w :=
              SimpleGraph.edist_triangle
          _ ≤ 2 * d + G.edist u w := add_le_add h1 (h2.trans h3)
          _ = G.edist u w + 2 * d := add_comm _ _
      · simp only [hfw, and_false, ↓reduceIte, add_zero]
        rw [← (hG.preconnected u w).coe_dist_eq_edist]
        exact edist_deleteEdges_le_of_ne hG hf hwu hfw
  calc ∑ w, (G.deleteEdges {s(u, v)}).edist u w
      ≤ ∑ w, (G.edist u w + if w ≠ u ∧ f w = v then (2 * d : ℕ∞) else 0) :=
        Finset.sum_le_sum fun w _ => hper w
    _ = ∑ w, G.edist u w + 2 * d * (univ.filter fun w => w ≠ u ∧ f w = v).card := by
        rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
          mul_comm]

end SimpleGraph
