/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Graph.ArcNetwork
public import MathlibExt.Combinatorics.HamidouneReverseConnectivity
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Certifying directed vertex expansion with a path embedding

Charge the weight of each embedded arc crossing the cut to the separator vertices visited by
its routes. The outgoing direction suffices: for a cut blocking the reverse direction, exchange
the two sides. Parallel witness arcs may be aggregated by their ordered endpoints.
-/

public section

namespace Digraph

open Finset MathlibExt.Combinatorics.Graph.ArcNetwork
open MathlibExt.Combinatorics.Graph.MaxFlowMinCutWanted (cutCapacity)
open MathlibExt.Combinatorics.HamidouneReverseConnectivityAIMCombinatoricsProblem191Wanted
  (IsDirectedPath)

variable {V : Type} {P : Type*} [DecidableEq V]

-- A route leaving L cannot arrive directly in R on its first exit from L.
private theorem hits_separator [Fintype V] (G : Digraph V) {L R : Finset V}
    (hn : ∀ u ∈ L, ∀ v ∈ R, ¬G.Adj u v) {p : List V} {a b : V}
    (hp : p.IsChain G.Adj) (ha : p.head? = some a) (hb : p.getLast? = some b)
    (hal : a ∈ L) (hbl : b ∉ L) : ∃ v ∈ (L ∪ R)ᶜ, v ∈ p := by
  induction p generalizing a with
  | nil => simp at ha
  | cons x xs ih =>
    obtain rfl : x = a := by simpa using ha
    cases xs with
    | nil =>
      obtain rfl : x = b := by simpa using hb
      exact (hbl hal).elim
    | cons y ys =>
      obtain ⟨hxy, htail⟩ := List.isChain_cons_cons.mp hp
      by_cases hy : y ∈ L
      · obtain ⟨v, hv, hmem⟩ := ih htail rfl (by simpa using hb) hy
        exact ⟨v, hv, List.mem_cons_of_mem _ hmem⟩
      · have hr : y ∉ R := fun h ↦ hn x hal y h hxy
        exact ⟨y, by simp [hy, hr], by simp⟩

private theorem crossing_weight_le [Fintype V] [Fintype P] [DecidableEq P]
    (G : Digraph V) (s t : P → V) (p : P → List V) (f : P → ℝ)
    (hf : ∀ i, 0 ≤ f i) (hp : ∀ i, IsDirectedPath G (p i) ∧ (p i).head? = some (s i) ∧
      (p i).getLast? = some (t i)) {c : ℝ} (hload : ∀ v, (∑ i with v ∈ p i, f i) ≤ c)
    (L R : Finset V) (hn : ∀ u ∈ L, ∀ v ∈ R, ¬G.Adj u v) :
    cutCapacity (aggregate s t f) L ≤ ((L ∪ R)ᶜ.card : ℝ) * c := by
  let S := (L ∪ R)ᶜ
  let crossing := univ.filter fun i ↦ s i ∈ L ∧ t i ∉ L
  rw [cutCapacity_aggregate_eq_sum_leaving]
  calc
    ∑ i ∈ crossing, f i ≤ ∑ i ∈ crossing, ∑ v ∈ S, (if v ∈ p i then f i else 0) := by
      apply sum_le_sum
      intro i hi
      obtain ⟨ha, hb⟩ := (mem_filter.mp hi).2
      obtain ⟨v, hv, hm⟩ := hits_separator G hn (hp i).1.2 (hp i).2.1 (hp i).2.2 ha hb
      have hpos (u : V) : 0 ≤ (if u ∈ p i then f i else 0) := by split <;> simp [hf]
      exact (ite_eq_left hm).ge.trans (single_le_sum (fun u _ ↦ hpos u) hv)
    _ = ∑ v ∈ S, ∑ i ∈ crossing, (if v ∈ p i then f i else 0) := sum_comm
    _ ≤ ∑ _v ∈ S, c := by
      apply sum_le_sum
      intro v _
      have h := hload v
      rw [sum_filter] at h
      apply le_trans _ h
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ ↦ by split <;> simp [hf]
    _ = _ := by simp [S]

/-- **Directed vertex expansion from routed edge expansion.** Let $G$ be a finite digraph.
Let $W$ be a weighted directed graph on the same vertices. At each vertex the sum of the incoming
and outgoing weights is at least one. Suppose that for every nontrivial cut, the weight leaving
its first side is at least $\phi>0$ times the smaller side volume, where volume sums these
weighted degrees. Route the weight of each ordered vertex pair along simple directed paths in
$G$ between its endpoints, with positive path weights and total weight at most $c>0$ visiting
any vertex. For disjoint nonempty sides $L,R$ with no arcs from one side to the other in at
least one direction, the remaining vertices number at least $(\phi/c)\min\{|L|,|R|\}$.

Source: A. Bernstein, M. Probst Gutenberg and T. Saranurak, *Deterministic Decremental
Reachability, SCC, and Shortest Paths via Directed Expanders and Congestion Balancing*,
[FOCS 2020, Definition 3.3 and Fact 3.4, pp. 5–6 of the authors' version](https://arxiv.org/pdf/2009.02584v3#page=8). -/
theorem vertex_expansion_of_path_embedding [Fintype V] [Fintype P] [DecidableEq P]
    (G : Digraph V) (w : V → V → ℝ) {φ c : ℝ} (hφ : 0 < φ) (hc : 0 < c)
    (hdeg : ∀ u, 1 ≤ ∑ v, (w u v + w v u))
    (hexp : ∀ U : Finset V, U.Nonempty → Uᶜ.Nonempty →
      φ * min (∑ u ∈ U, ∑ v, (w u v + w v u)) (∑ u ∈ Uᶜ, ∑ v, (w u v + w v u)) ≤
        cutCapacity w U)
    (s t : P → V) (p : P → List V) (f : P → ℝ) (hf : ∀ i, 0 < f i)
    (hp : ∀ i, IsDirectedPath G (p i) ∧ (p i).head? = some (s i) ∧
      (p i).getLast? = some (t i)) (hweight : aggregate s t f = w)
    (hload : ∀ v, (∑ i with v ∈ p i, f i) ≤ c)
    (L R : Finset V) (hl : L.Nonempty) (hr : R.Nonempty) (hd : Disjoint L R)
    (hcut : (∀ u ∈ L, ∀ v ∈ R, ¬G.Adj u v) ∨ (∀ u ∈ R, ∀ v ∈ L, ¬G.Adj u v)) :
    φ / c * min (L.card : ℝ) R.card ≤ ((L ∪ R)ᶜ.card : ℝ) := by
  have vol (U : Finset V) : (U.card : ℝ) ≤ ∑ u ∈ U, ∑ v, (w u v + w v u) :=
    calc (U.card : ℝ) = ∑ _u ∈ U, (1 : ℝ) := by simp
         _ ≤ _ := sum_le_sum fun u _ ↦ hdeg u
  have one_side (A B : Finset V) (ha : A.Nonempty) (hb : B.Nonempty) (hd' : Disjoint A B)
      (hno : ∀ u ∈ A, ∀ v ∈ B, ¬G.Adj u v) :
      φ / c * min (A.card : ℝ) B.card ≤ ((A ∪ B)ᶜ.card : ℝ) := by
    have hs : B ⊆ Aᶜ := fun v hv ↦ mem_compl.mpr fun h ↦ disjoint_left.mp hd' h hv
    have hcard : (B.card : ℝ) ≤ Aᶜ.card := by exact_mod_cast card_le_card hs
    have hc1 := (mul_le_mul_of_nonneg_left (min_le_min (vol A) (hcard.trans (vol Aᶜ))) hφ.le).trans
      (hexp A ha (hb.mono hs))
    have hc2 := crossing_weight_le G s t p f (fun i ↦ (hf i).le) hp hload A B hno
    rw [hweight] at hc2
    rw [div_mul_eq_mul_div, div_le_iff₀ hc]
    exact hc1.trans hc2
  rcases hcut with h | h
  · exact one_side L R hl hr hd h
  · simpa only [min_comm (R.card : ℝ) L.card, union_comm R L] using one_side R L hr hl hd.symm h

end Digraph
