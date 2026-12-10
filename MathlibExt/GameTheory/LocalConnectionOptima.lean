/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.LocalConnectionGame
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.Tactic.Linarith

/-!
# Social optima of the local connection game

On a finite vertex set with `n` vertices and edge price `α`, every graph has network cost at
least `α|E| + 2n(n - 1) - 2|E|`, with equality exactly for the graphs of diameter at most `2`.
Hence the complete graph is the unique optimum for `α < 2`, the stars are the optima for `α > 2`,
and the connected graphs of diameter at most `2` are the optima for `α = 2`.

## Main results

* `networkCost_optima`: the lower bound, its case of equality and the optima.

The other declarations are private helpers.

## Implementation notes

* **The bound.** A pair of distinct vertices is at distance `1` when adjacent and at distance at
  least `2` otherwise. The `2|E|` ordered pairs of adjacent vertices and the `n(n - 1) - 2|E|`
  other ordered pairs of distinct vertices give the bound, which a graph attains exactly when
  all its distances are at most `2`. As a function of `|E|` the bound is
  `2n(n - 1) + (α - 2)|E|`, and `n - 1 ≤ |E| ≤ n(n - 1)/2` for a connected graph, while a
  disconnected graph has infinite network cost.
* **Stars.** For `α > 2` an optimum has `n - 1` edges and diameter at most `2`, so it is a tree
  of diameter at most `2`. Take an edge `ab` of such a tree: deleting it separates `a` from `b`.
  If neither `a` nor `b` is adjacent to every other vertex, short paths between their
  non-neighbors join `a` to `b` without the edge `ab`. So the tree has a vertex adjacent to every
  other vertex, and having no triangle it is the star at that vertex
  (`SimpleGraph.eq_starGraph_of_isUniversal_of_cliqueFree_three`).

## References

* É. Tardos and T. Wexler, *Network Formation Games and the Potential Function Method*, in
  N. Nisan, T. Roughgarden, É. Tardos and V. V. Vazirani (eds.), *Algorithmic Game Theory*,
  Cambridge University Press, 2007, Chapter 19, pp. 487–516, read as posted by É. Tardos at
  Cornell University: §19.2.2, Lemma 19.1 and its proof.
* A. Fabrikant, A. Luthra, E. Maneva, C. H. Papadimitriou and S. Shenker, *On a Network
  Creation Game*, Proceedings of the Twenty-Second Annual Symposium on Principles of Distributed
  Computing (PODC 2003), ACM, 2003, 347–351 (not read).
-/

@[expose] public section

namespace MathlibExt.GameTheory.LocalConnection

open scoped NNReal ENNReal
open Finset SimpleGraph

variable {V : Type*}

open Classical in
private theorem pairBound_le_edist (G : SimpleGraph V) (u v : V) :
    (((if u = v then 0 else if G.Adj u v then 1 else 2 : ℕ)) : ℕ∞) ≤ G.edist u v := by
  split_ifs with h1 h2
  · simp
  · rw [edist_eq_one_iff_adj.mpr h2]
    simp
  · have h0 : G.edist u v ≠ 0 := fun h => h1 (edist_eq_zero_iff.mp h)
    have h1' : G.edist u v ≠ 1 := fun h => h2 (edist_eq_one_iff_adj.mp h)
    generalize G.edist u v = x at h0 h1' ⊢
    induction x using ENat.recTopCoe with
    | top => exact le_top
    | coe k =>
      norm_cast at h0 h1' ⊢
      omega

section Bound

variable [Fintype V]

open Classical in
private theorem sum_pairBound (G : SimpleGraph V) :
    ∑ u, ∑ v, (if u = v then 0 else if G.Adj u v then 1 else 2 : ℕ) =
      2 * Fintype.card V * (Fintype.card V - 1) - 2 * Nat.card G.edgeSet := by
  have hdeg : ∑ u, ∑ v, (if G.Adj u v then 1 else 0 : ℕ) = 2 * Nat.card G.edgeSet := by
    rw [Nat.card_eq_fintype_card, ← edgeFinset_card, ← sum_degrees_eq_twice_card_edges]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_boole, ← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
    simp
  have hall : ∑ u : V, ∑ v : V, (if u = v then 0 else 2 : ℕ) =
      2 * Fintype.card V * (Fintype.card V - 1) := by
    have : ∀ u : V, ∑ v, (if u = v then 0 else 2 : ℕ) = 2 * (Fintype.card V - 1) := by
      intro u
      have h1 : ∑ v, (if u = v then 0 else 2 : ℕ) + ∑ v, (if u = v then 2 else 0 : ℕ) =
          ∑ _v : V, 2 := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun v _ => by split_ifs <;> rfl
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const, card_univ,
        smul_eq_mul] at h1
      have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨u⟩
      omega
    simp only [this, Finset.sum_const, card_univ, smul_eq_mul]
    ring
  have hsplit : ∑ u, ∑ v, (if u = v then 0 else if G.Adj u v then 1 else 2 : ℕ) +
      ∑ u, ∑ v, (if G.Adj u v then 1 else 0 : ℕ) =
        ∑ u : V, ∑ v : V, (if u = v then 0 else 2 : ℕ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases h1 : u = v
    · subst h1
      simp
    · by_cases h2 : G.Adj u v <;> simp [h1, h2]
  omega

private theorem bound_le_totalDistance (G : SimpleGraph V) :
    ((2 * Fintype.card V * (Fintype.card V - 1) - 2 * Nat.card G.edgeSet : ℕ) : ℝ≥0∞) ≤
      totalDistance G := by
  classical
  rw [← sum_pairBound G, Nat.cast_sum]
  unfold totalDistance distanceCost
  refine Finset.sum_le_sum fun u _ => ?_
  rw [Nat.cast_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [← ENat.toENNReal_coe]
  exact ENat.toENNReal_le.mpr (pairBound_le_edist G u v)

private theorem totalDistance_eq_of_ediam_le (G : SimpleGraph V) (h : G.ediam ≤ 2) :
    totalDistance G =
      ((2 * Fintype.card V * (Fintype.card V - 1) - 2 * Nat.card G.edgeSet : ℕ) : ℝ≥0∞) := by
  classical
  rw [← sum_pairBound G, Nat.cast_sum]
  unfold totalDistance distanceCost
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← ENat.toENNReal_coe]
  congr 1
  have h2 := ediam_le_iff.mp h u v
  have hle := pairBound_le_edist G u v
  split_ifs at hle ⊢ with h1 h3
  · subst h1
    simp
  · simp [edist_eq_one_iff_adj.mpr h3]
  · exact le_antisymm (by exact_mod_cast h2) hle

private theorem bound_lt_totalDistance (G : SimpleGraph V) (h : ¬G.ediam ≤ 2) :
    ((2 * Fintype.card V * (Fintype.card V - 1) - 2 * Nat.card G.edgeSet : ℕ) : ℝ≥0∞) <
      totalDistance G := by
  classical
  obtain ⟨u₀, v₀, huv⟩ : ∃ u v, ¬G.edist u v ≤ 2 := by
    simpa [ediam_le_iff] using h
  have key : (((2 * Fintype.card V * (Fintype.card V - 1) - 2 * Nat.card G.edgeSet) + 1 : ℕ) :
      ℝ≥0∞) ≤ totalDistance G := by
    rw [← sum_pairBound G]
    have hsum : ∑ u, ∑ v, ((if u = v then 0 else if G.Adj u v then 1 else 2 : ℕ) +
        (if u = u₀ ∧ v = v₀ then 1 else 0 : ℕ)) =
        ∑ u, ∑ v, (if u = v then 0 else if G.Adj u v then 1 else 2 : ℕ) + 1 := by
      simp only [Finset.sum_add_distrib, ite_and]
      simp
    rw [← hsum, Nat.cast_sum]
    unfold totalDistance distanceCost
    refine Finset.sum_le_sum fun u _ => ?_
    rw [Nat.cast_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [← ENat.toENNReal_coe]
    refine ENat.toENNReal_le.mpr ?_
    by_cases hp : u = u₀ ∧ v = v₀
    · obtain ⟨rfl, rfl⟩ := hp
      have h1 : u ≠ v := by
        rintro rfl
        exact huv (by simp)
      have h2 : ¬G.Adj u v := by
        intro h
        exact huv (by rw [edist_eq_one_iff_adj.mpr h]; norm_num)
      simp only [h1, h2, ite_false, and_self, ite_true]
      exact Order.add_one_le_of_lt (by exact_mod_cast not_le.mp huv)
    · simp only [hp, ite_false, add_zero]
      exact pairBound_le_edist G u v
  calc _ < _ + 1 := ENNReal.lt_add_right (ENNReal.natCast_ne_top _) one_ne_zero
    _ = _ := (Nat.cast_succ _).symm
    _ ≤ _ := key

private theorem networkCost_eq_bound_iff (α : ℝ≥0) (G : SimpleGraph V) :
    networkCost α G = (α : ℝ≥0∞) * Nat.card G.edgeSet +
        ((2 * Fintype.card V * (Fintype.card V - 1) - 2 * Nat.card G.edgeSet : ℕ) : ℝ≥0∞) ↔
      G.ediam ≤ 2 := by
  refine ⟨fun h => ?_, fun h => by rw [networkCost, totalDistance_eq_of_ediam_le G h]⟩
  by_contra h'
  have hlt : (α : ℝ≥0∞) * Nat.card G.edgeSet +
      ((2 * Fintype.card V * (Fintype.card V - 1) - 2 * Nat.card G.edgeSet : ℕ) : ℝ≥0∞) <
      (α : ℝ≥0∞) * Nat.card G.edgeSet + totalDistance G :=
    ENNReal.add_lt_add_left (ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.natCast_ne_top _))
      (bound_lt_totalDistance G h')
  exact hlt.ne (by rw [← h]; rfl)

private theorem networkCost_eq_top [Nonempty V] (α : ℝ≥0) {G : SimpleGraph V}
    (h : ¬G.Connected) : networkCost α G = ⊤ := by
  have hpre : ¬G.Preconnected := fun hp => h ((connected_iff G).mpr ⟨hp, inferInstance⟩)
  obtain ⟨u, v, huv⟩ : ∃ u v, ¬G.Reachable u v := by simpa [Preconnected] using hpre
  have : totalDistance G = ⊤ := by
    unfold totalDistance distanceCost
    refine ENNReal.sum_eq_top.mpr ⟨u, mem_univ _, ENNReal.sum_eq_top.mpr ⟨v, mem_univ _, ?_⟩⟩
    rw [edist_eq_top_of_not_reachable huv, ENat.toENNReal_top]
  rw [networkCost, this, add_top]

private theorem two_mul_card_edgeSet_le (G : SimpleGraph V) :
    2 * Nat.card G.edgeSet ≤ 2 * Fintype.card V * (Fintype.card V - 1) := by
  classical
  have h := card_edgeFinset_le_card_choose_two (G := G)
  rw [Nat.choose_two_right] at h
  have h' := Nat.div_le_self (Fintype.card V * (Fintype.card V - 1)) 2
  rw [Nat.card_eq_fintype_card, ← edgeFinset_card, mul_assoc]
  generalize Fintype.card V * (Fintype.card V - 1) = k at h h'
  omega

end Bound

private theorem bound_eq_coe (α : ℝ≥0) (K m : ℕ) :
    (α : ℝ≥0∞) * m + ((K - 2 * m : ℕ) : ℝ≥0∞) =
      ((α * m + ((K - 2 * m : ℕ) : ℝ≥0) : ℝ≥0) : ℝ≥0∞) := by
  push_cast
  rfl

private theorem bound_coe_toReal (α : ℝ≥0) {K m : ℕ} (h : 2 * m ≤ K) :
    ((α * m + ((K - 2 * m : ℕ) : ℝ≥0) : ℝ≥0) : ℝ) = α * m + K - 2 * m := by
  rw [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_natCast, Nat.cast_sub h]
  push_cast
  ring

private theorem bound_le_bound (α : ℝ≥0) {K m m' : ℕ} (hm : 2 * m ≤ K) (hm' : 2 * m' ≤ K)
    (h : (2 - (α : ℝ)) * ((m' : ℝ) - m) ≤ 0) :
    (α : ℝ≥0∞) * m + ((K - 2 * m : ℕ) : ℝ≥0∞) ≤ α * m' + ((K - 2 * m' : ℕ) : ℝ≥0∞) := by
  rw [bound_eq_coe, bound_eq_coe, ENNReal.coe_le_coe, ← NNReal.coe_le_coe,
    bound_coe_toReal α hm, bound_coe_toReal α hm']
  nlinarith

private theorem bound_lt_bound (α : ℝ≥0) {K m m' : ℕ} (hm : 2 * m ≤ K) (hm' : 2 * m' ≤ K)
    (h : (2 - (α : ℝ)) * ((m' : ℝ) - m) < 0) :
    (α : ℝ≥0∞) * m + ((K - 2 * m : ℕ) : ℝ≥0∞) < α * m' + ((K - 2 * m' : ℕ) : ℝ≥0∞) := by
  rw [bound_eq_coe, bound_eq_coe, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe,
    bound_coe_toReal α hm, bound_coe_toReal α hm']
  nlinarith

private theorem two_mul_mul_sub_one_sub (n : ℕ) :
    2 * n * (n - 1) - 2 * (n - 1) = 2 * (n - 1) ^ 2 := by
  cases n with
  | zero => simp
  | succ k =>
    simp only [Nat.add_sub_cancel]
    have : 2 * (k + 1) * k = 2 * k ^ 2 + 2 * k := by ring
    omega

section Star

private theorem exists_adj_adj_of_edist_le_two {G : SimpleGraph V} {u v : V}
    (h : G.edist u v ≤ 2) (huv : u ≠ v) (hadj : ¬G.Adj u v) : ∃ w, G.Adj u w ∧ G.Adj w v := by
  have h0 : G.edist u v ≠ 0 := fun h => huv (edist_eq_zero_iff.mp h)
  have h1 : G.edist u v ≠ 1 := fun h => hadj (edist_eq_one_iff_adj.mp h)
  have h2 : G.edist u v = (2 : ℕ) := by
    generalize G.edist u v = x at h h0 h1 ⊢
    induction x using ENat.recTopCoe with
    | top => exact absurd h (by decide)
    | coe k =>
      norm_cast at h h0 h1 ⊢
      omega
  obtain ⟨p, hp⟩ := exists_walk_of_edist_eq_coe h2
  cases p with
  | nil => simp at hp
  | cons h₁ p =>
    cases p with
    | nil => simp at hp
    | cons h₂ p =>
      cases p with
      | nil => exact ⟨_, h₁, h₂⟩
      | cons h₃ p => simp at hp

private theorem not_reachable_deleteEdges {G : SimpleGraph V} (hG : G.IsAcyclic) {a b : V}
    (h : G.Adj a b) : ¬(G.deleteEdges {s(a, b)}).Reachable a b :=
  isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp hG h)

private theorem adj_of_not_adj_of_isAcyclic {G : SimpleGraph V} (hG : G.IsAcyclic)
    (hd : ∀ u v, G.edist u v ≤ 2) {a b x : V} (hab : G.Adj a b) (hax : a ≠ x)
    (hnax : ¬G.Adj a x) : G.Adj b x := by
  have hnr := not_reachable_deleteEdges hG hab
  have hdel : ∀ {p q : V}, G.Adj p q → s(p, q) ≠ s(a, b) →
      (G.deleteEdges {s(a, b)}).Adj p q := fun hpq hne => by simp [hpq, hne]
  have hab' : a ≠ b := hab.ne
  obtain ⟨w, haw, hwx⟩ := exists_adj_adj_of_edist_le_two (hd a x) hax hnax
  by_contra hbx
  have hwb : w ≠ b := by
    rintro rfl
    exact hbx hwx
  have hxb : x ≠ b := by
    rintro rfl
    exact hnax hab
  have hwa : w ≠ a := haw.ne.symm
  have hxa : x ≠ a := hax.symm
  have e1 := hdel haw (by simp [hwb, hab'])
  have e2 := hdel hwx (by simp [hwa, hwb])
  by_cases hxb' : G.Adj x b
  · have e3 := hdel hxb' (by simp [hxa, hxb])
    exact hnr (e1.reachable.trans (e2.reachable.trans e3.reachable))
  · obtain ⟨t, hxt, htb⟩ := exists_adj_adj_of_edist_le_two (hd x b) hxb hxb'
    have hta : t ≠ a := by
      rintro rfl
      exact hnax hxt.symm
    have e3 := hdel hxt (by simp [hxa, hxb])
    have e4 := hdel htb (by simp [hta, hab'.symm])
    exact hnr (e1.reachable.trans (e2.reachable.trans (e3.reachable.trans e4.reachable)))

private theorem isUniversal_or_isUniversal {G : SimpleGraph V} (hG : G.IsAcyclic)
    (hd : ∀ u v, G.edist u v ≤ 2) {a b : V} (hab : G.Adj a b) :
    G.IsUniversal a ∨ G.IsUniversal b := by
  by_contra! h
  obtain ⟨ha, hb⟩ := h
  simp only [IsUniversal, not_forall] at ha hb
  obtain ⟨x, hax, hnax⟩ := ha
  obtain ⟨y, hby, hnby⟩ := hb
  have hbx : G.Adj b x := adj_of_not_adj_of_isAcyclic hG hd hab hax hnax
  have hay : G.Adj a y := adj_of_not_adj_of_isAcyclic hG hd hab.symm hby hnby
  have hnr := not_reachable_deleteEdges hG hab
  have hdel : ∀ {p q : V}, G.Adj p q → s(p, q) ≠ s(a, b) →
      (G.deleteEdges {s(a, b)}).Adj p q := fun hpq hne => by simp [hpq, hne]
  have hab' : a ≠ b := hab.ne
  have hxy : x ≠ y := by
    rintro rfl
    exact hnby hbx
  have hya : y ≠ a := hay.ne.symm
  have hyb : y ≠ b := hby.symm
  have hxa : x ≠ a := hax.symm
  have hxb : x ≠ b := hbx.ne.symm
  have e1 := hdel hay (by simp [hyb, hab'])
  have eL := hdel hbx.symm (by simp [hxa, hxb])
  by_cases hyx : G.Adj y x
  · have e2 := hdel hyx (by simp [hya, hyb])
    exact hnr (e1.reachable.trans (e2.reachable.trans eL.reachable))
  · obtain ⟨t, hyt, htx⟩ := exists_adj_adj_of_edist_le_two (hd y x) hxy.symm hyx
    have e2 := hdel hyt (by simp [hya, hyb])
    have e3 := hdel htx (by simp [hxa, hxb])
    exact hnr (e1.reachable.trans (e2.reachable.trans (e3.reachable.trans eL.reachable)))

private theorem exists_eq_starGraph [Nonempty V] {G : SimpleGraph V} (hG : G.IsAcyclic)
    (hdiam : G.ediam ≤ 2) : ∃ c, G = starGraph c := by
  have hd := ediam_le_iff.mp hdiam
  obtain ⟨c, hc⟩ : ∃ c, G.IsUniversal c := by
    by_cases he : ∃ a b, G.Adj a b
    · obtain ⟨a, b, hab⟩ := he
      rcases isUniversal_or_isUniversal hG hd hab with h | h
      exacts [⟨a, h⟩, ⟨b, h⟩]
    · simp only [not_exists] at he
      obtain ⟨c⟩ := ‹Nonempty V›
      refine ⟨c, fun w hcw => ?_⟩
      obtain ⟨t, hct, _⟩ := exists_adj_adj_of_edist_le_two (hd c w) hcw (he c w)
      exact absurd hct (he c t)
  exact ⟨c, eq_starGraph_of_isUniversal_of_cliqueFree_three hc hG.cliqueFree_three⟩

end Star

/-- **Social optima of the local connection game.** Let $n = |V| \ge 1$. For $\alpha \ge 2$ the
star minimizes network cost, with cost $\alpha (n-1) + 2(n-1)^2$; for $0 \le \alpha \le 2$ the
complete graph minimizes network cost. More precisely, every graph has network cost at least
$\alpha|E| + 2n(n-1) - 2|E|$, and a graph attains this lower bound iff its diameter is at most $2$;
hence for $0 \le \alpha < 2$ the complete graph is the unique optimum, for $\alpha > 2$ the optima
are exactly the stars, and for $\alpha = 2$ the optima are exactly the connected graphs of diameter
at most $2$.

Here, with edge price $\alpha \ge 0$, the network cost of a graph $H$ on the finite vertex set $V$
is $\alpha|E(H)| + \sum_{u,v} d_H(u,v)$, summed over ordered pairs, with distance $+\infty$ between
vertices in different components, and an optimum is a graph on $V$ of least network cost. The star
with center $c$ joins $c$ to every other vertex and has no other edge. The diameter of a graph is
the largest distance between two of its vertices, so a disconnected graph has infinite diameter.

Source's version: the source proves that for $\alpha \ge 2$ any star is optimal and for
$\alpha \le 2$ the complete graph is optimal. Its proof bounds the network cost of a connected
graph with $m$ edges below by $(\alpha - 2)m + 2n(n-1)$, which a star and the complete graph
attain.

Source: derived here, for Lemma 19.1 of É. Tardos and T. Wexler, "Network Formation Games and the
Potential Function Method", in N. Nisan, T. Roughgarden, É. Tardos and V. V. Vazirani (eds.),
*Algorithmic Game Theory*, Cambridge University Press, 2007, Chapter 19, pp. 487–516, read as
posted by É. Tardos at Cornell University: §19.2.2, Lemma 19.1 and its proof, which is stated there
as the optimality of every star when $\alpha \ge 2$ and of the complete graph when
$\alpha \le 2$, without the case of equality in the lower bound or a description of all optima.

Source: A. Fabrikant, A. Luthra, E. Maneva, C. H. Papadimitriou and S. Shenker, "On a Network
Creation Game", Proceedings of the Twenty-Second Annual Symposium on Principles of Distributed
Computing (PODC 2003), ACM, 2003, 347–351 (not read). -/
theorem networkCost_optima [Fintype V] [Nonempty V] (α : ℝ≥0) :
    (∀ c : V, networkCost α (starGraph c) =
      (α : ℝ≥0∞) * (Fintype.card V - 1 : ℕ) + 2 * ((Fintype.card V - 1 : ℕ) : ℝ≥0∞) ^ 2) ∧
    (2 ≤ α → ∀ (c : V) (G : SimpleGraph V), networkCost α (starGraph c) ≤ networkCost α G) ∧
    (α ≤ 2 → ∀ G : SimpleGraph V, networkCost α (⊤ : SimpleGraph V) ≤ networkCost α G) ∧
    (∀ G : SimpleGraph V, (α : ℝ≥0∞) * Nat.card G.edgeSet +
        ((2 * Fintype.card V * (Fintype.card V - 1) - 2 * Nat.card G.edgeSet : ℕ) : ℝ≥0∞) ≤
      networkCost α G) ∧
    (∀ G : SimpleGraph V, networkCost α G = (α : ℝ≥0∞) * Nat.card G.edgeSet +
        ((2 * Fintype.card V * (Fintype.card V - 1) - 2 * Nat.card G.edgeSet : ℕ) : ℝ≥0∞) ↔
      G.ediam ≤ 2) ∧
    (α < 2 → ∀ G : SimpleGraph V, (∀ H : SimpleGraph V, networkCost α G ≤ networkCost α H) ↔
      G = ⊤) ∧
    (2 < α → ∀ G : SimpleGraph V, (∀ H : SimpleGraph V, networkCost α G ≤ networkCost α H) ↔
      ∃ c, G = starGraph c) ∧
    (α = 2 → ∀ G : SimpleGraph V, (∀ H : SimpleGraph V, networkCost α G ≤ networkCost α H) ↔
      G.Connected ∧ G.ediam ≤ 2) := by
  classical
  have hKG : ∀ G : SimpleGraph V,
      2 * Nat.card G.edgeSet ≤ 2 * Fintype.card V * (Fintype.card V - 1) :=
    two_mul_card_edgeSet_le
  have hbound : ∀ G : SimpleGraph V, (α : ℝ≥0∞) * Nat.card G.edgeSet +
      ((2 * Fintype.card V * (Fintype.card V - 1) - 2 * Nat.card G.edgeSet : ℕ) : ℝ≥0∞) ≤
      networkCost α G := fun G => add_le_add le_rfl (bound_le_totalDistance G)
  have hGchoose : ∀ G : SimpleGraph V, Nat.card G.edgeSet ≤ (Fintype.card V).choose 2 :=
    fun G => by
      rw [Nat.card_eq_fintype_card, ← edgeFinset_card]
      exact card_edgeFinset_le_card_choose_two
  have hconn : ∀ G : SimpleGraph V, G.Connected → Fintype.card V - 1 ≤ Nat.card G.edgeSet :=
    fun G hG => by
      have := hG.card_vert_le_card_edgeSet_add_one
      rw [Nat.card_eq_fintype_card] at this
      omega
  -- the star
  have hstar_card : ∀ c : V, Nat.card (starGraph c).edgeSet = Fintype.card V - 1 := fun c => by
    have := (isTree_iff_connected_and_card.mp (isTree_starGraph c)).2
    rw [Nat.card_eq_fintype_card (α := V)] at this
    omega
  have hstar_diam : ∀ c : V, (starGraph c).ediam ≤ 2 := fun c => by
    refine ediam_le_iff.mpr fun u v => ?_
    by_cases huv : u = v
    · subst huv
      simp
    by_cases hadj : (starGraph c).Adj u v
    · rw [edist_eq_one_iff_adj.mpr hadj]
      norm_num
    · have huc : u ≠ c := fun h => hadj (starGraph_adj.mpr ⟨huv, Or.inl h⟩)
      have hvc : v ≠ c := fun h => hadj (starGraph_adj.mpr ⟨huv, Or.inr h⟩)
      have h1 : (starGraph c).Adj u c := by simp [starGraph_adj, huc]
      have h2 : (starGraph c).Adj c v := by simp [starGraph_adj, hvc.symm]
      calc (starGraph c).edist u v ≤ (Walk.cons h1 (Walk.cons h2 Walk.nil)).length :=
            edist_le _
        _ = 2 := by simp
  have hKstar : 2 * (Fintype.card V - 1) ≤ 2 * Fintype.card V * (Fintype.card V - 1) := by
    obtain ⟨c⟩ := ‹Nonempty V›
    exact hstar_card c ▸ hKG (starGraph c)
  have hstar_cost : ∀ c : V, networkCost α (starGraph c) =
      (α : ℝ≥0∞) * (Fintype.card V - 1 : ℕ) +
        ((2 * Fintype.card V * (Fintype.card V - 1) - 2 * (Fintype.card V - 1) : ℕ) : ℝ≥0∞) :=
    fun c => by rw [(networkCost_eq_bound_iff α _).mpr (hstar_diam c), hstar_card c]
  -- the complete graph
  have htop_card : Nat.card (⊤ : SimpleGraph V).edgeSet = (Fintype.card V).choose 2 := by
    rw [Nat.card_eq_fintype_card, ← edgeFinset_card, card_edgeFinset_top_eq_card_choose_two]
  have htop_diam : (⊤ : SimpleGraph V).ediam ≤ 2 := by
    refine ediam_le_iff.mpr fun u v => ?_
    by_cases huv : u = v
    · subst huv
      simp
    · rw [edist_eq_one_iff_adj.mpr (by simpa using huv)]
      norm_num
  have hKtop : 2 * (Fintype.card V).choose 2 ≤ 2 * Fintype.card V * (Fintype.card V - 1) :=
    htop_card ▸ hKG ⊤
  have htop_cost : networkCost α (⊤ : SimpleGraph V) =
      (α : ℝ≥0∞) * ((Fintype.card V).choose 2 : ℕ) +
      ((2 * Fintype.card V * (Fintype.card V - 1) - 2 * (Fintype.card V).choose 2 : ℕ) :
        ℝ≥0∞) := by
    rw [(networkCost_eq_bound_iff α _).mpr htop_diam, htop_card]
  have hstar_le : 2 ≤ α → ∀ (c : V) (G : SimpleGraph V),
      networkCost α (starGraph c) ≤ networkCost α G := by
    intro hα c G
    by_cases hG : G.Connected
    · rw [hstar_cost c]
      refine (bound_le_bound α hKstar (hKG G) ?_).trans (hbound G)
      have h1 : (2 : ℝ) ≤ α := by exact_mod_cast hα
      have h2 : ((Fintype.card V - 1 : ℕ) : ℝ) ≤ Nat.card G.edgeSet := by
        exact_mod_cast hconn G hG
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    · rw [networkCost_eq_top α hG]
      exact le_top
  have htop_le : α ≤ 2 → ∀ G : SimpleGraph V,
      networkCost α (⊤ : SimpleGraph V) ≤ networkCost α G := by
    intro hα G
    rw [htop_cost]
    refine (bound_le_bound α hKtop (hKG G) ?_).trans (hbound G)
    have h1 : (α : ℝ) ≤ 2 := by exact_mod_cast hα
    have h2 : (Nat.card G.edgeSet : ℝ) ≤ ((Fintype.card V).choose 2 : ℕ) := by
      exact_mod_cast hGchoose G
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  refine ⟨fun c => ?_, hstar_le, htop_le, hbound, networkCost_eq_bound_iff α, ?_, ?_, ?_⟩
  · rw [hstar_cost c, two_mul_mul_sub_one_sub]
    norm_cast
  · intro hα G
    refine ⟨fun hopt => ?_, fun h => h ▸ htop_le hα.le⟩
    have hm : Nat.card G.edgeSet = (Fintype.card V).choose 2 := by
      by_contra hne
      have hlt : Nat.card G.edgeSet < (Fintype.card V).choose 2 := lt_of_le_of_ne (hGchoose G) hne
      have h1 : (α : ℝ) < 2 := by exact_mod_cast hα
      have h2 : (Nat.card G.edgeSet : ℝ) < ((Fintype.card V).choose 2 : ℕ) := by
        exact_mod_cast hlt
      have h3 := bound_lt_bound α hKtop (hKG G)
        (mul_neg_of_pos_of_neg (by linarith) (by linarith))
      have h4 := (hbound G).trans (hopt ⊤)
      rw [htop_cost] at h4
      exact lt_irrefl _ (h3.trans_le h4)
    apply edgeFinset_inj.mp
    refine Finset.eq_of_subset_of_card_le (edgeFinset_mono le_top) ?_
    rw [card_edgeFinset_top_eq_card_choose_two, ← hm, Nat.card_eq_fintype_card, edgeFinset_card]
  · intro hα G
    refine ⟨fun hopt => ?_, fun ⟨c, hc⟩ => hc ▸ hstar_le hα.le c⟩
    obtain ⟨c₀⟩ := ‹Nonempty V›
    have hcost := hopt (starGraph c₀)
    rw [hstar_cost c₀] at hcost
    have hG : G.Connected := by
      by_contra hG
      rw [networkCost_eq_top α hG] at hcost
      have hfin : (α : ℝ≥0∞) * (Fintype.card V - 1 : ℕ) +
          ((2 * Fintype.card V * (Fintype.card V - 1) - 2 * (Fintype.card V - 1) : ℕ) : ℝ≥0∞) <
            ⊤ :=
        ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.coe_lt_top (ENNReal.natCast_lt_top _),
          ENNReal.natCast_lt_top _⟩
      exact lt_irrefl _ (hcost.trans_lt hfin)
    have hm : Nat.card G.edgeSet = Fintype.card V - 1 := by
      by_contra hne
      have hlt : Fintype.card V - 1 < Nat.card G.edgeSet :=
        lt_of_le_of_ne (hconn G hG) (Ne.symm hne)
      have h1 : (2 : ℝ) < α := by exact_mod_cast hα
      have h2 : ((Fintype.card V - 1 : ℕ) : ℝ) < Nat.card G.edgeSet := by exact_mod_cast hlt
      have h3 := bound_lt_bound α hKstar (hKG G)
        (mul_neg_of_neg_of_pos (by linarith) (by linarith))
      exact lt_irrefl _ (h3.trans_le ((hbound G).trans hcost))
    have hdiam : G.ediam ≤ 2 := by
      refine (networkCost_eq_bound_iff α G).mp (le_antisymm ?_ (hbound G))
      rw [hm]
      exact hcost
    have htree : G.IsTree := isTree_iff_connected_and_card.mpr ⟨hG, by
      rw [hm, Nat.card_eq_fintype_card]
      have := Fintype.card_pos (α := V)
      omega⟩
    exact exists_eq_starGraph htree.2 hdiam
  · rintro rfl G
    refine ⟨fun hopt => ?_, fun ⟨_, hdiam⟩ H => ?_⟩
    · have hdiam : G.ediam ≤ 2 := by
        refine (networkCost_eq_bound_iff 2 G).mp (le_antisymm ?_ (hbound G))
        calc networkCost 2 G ≤ networkCost 2 ⊤ := hopt ⊤
          _ = _ := htop_cost
          _ ≤ _ := bound_le_bound 2 hKtop (hKG G) (by norm_num)
      exact ⟨connected_of_ediam_ne_top (ne_top_of_le_ne_top (by decide) hdiam), hdiam⟩
    · rw [(networkCost_eq_bound_iff 2 G).mpr hdiam]
      exact (bound_le_bound 2 (hKG G) (hKG H) (by norm_num)).trans (hbound H)

end MathlibExt.GameTheory.LocalConnection
