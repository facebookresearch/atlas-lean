/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.LocalConnectionGame
public import MathlibExt.Combinatorics.SimpleGraph.DeleteEdgeDistance
public import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.Tactic.Ring

/-!
# The social cost of a diameter-d equilibrium in the local connection game

In the local connection game, each vertex buys links to other vertices at price `α` each and
pays its distances to all vertices in the resulting graph. If a pure Nash equilibrium forms a
graph of diameter at most `d`, its social cost is at most `3d` times the social cost of every
profile.

## Main definitions

* `IsNashEquilibrium`: no vertex lowers its cost by changing its own purchases.

## Main results

* `socialCost_le_three_mul_of_isNashEquilibrium`: the social cost of a pure Nash equilibrium
  whose graph has diameter at most `d` is at most `3d` times the social cost of every profile.

The other declarations are private lemmas.

## Implementation notes

The proof splits the social cost of the equilibrium `s` into its distance sum, at most
`d n (n - 1)` on `n` vertices, and its purchases. A purchase of a bridge cannot be dropped
without disconnecting the graph; at a positive price no link is bought twice at equilibrium, so
bridges are bought at most `n - 1` times (`SimpleGraph.Connected.ncard_isBridge_add_one_le`). A
purchase of a link `uv` that is not a bridge can be dropped, which raises the distances from `u`
by at most `2d` at each vertex whose chosen first step from `u` is `v`
(`SimpleGraph.sum_edist_deleteEdges_le`). Equilibrium makes the price at most that increase;
summed over the links each vertex buys, the purchases that are not bridges cost at most
`2d n (n - 1)`. Every profile costs at least `α (n - 1) + n (n - 1)`: a connected graph has at
least `n - 1` links and every distance between distinct vertices is at least `1`, and a profile
whose graph is disconnected costs `∞`.

## References

* É. Tardos and T. Wexler, "Network Formation Games and the Potential Function Method", in
  N. Nisan, T. Roughgarden, É. Tardos and V. V. Vazirani (eds.), *Algorithmic Game Theory*,
  Cambridge University Press (2007), Chapter 19, doi:10.1017/CBO9780511800481.021 (published
  version, not read); read as posted by É. Tardos, with its numbering: Section 19.2.1 and
  Section 19.2.3, Lemma 19.4 and its proof.
* A. Fabrikant, A. Luthra, E. Maneva, C. H. Papadimitriou and S. Shenker, "On a network creation
  game", *Proceedings of the Twenty-Second Annual Symposium on Principles of Distributed
  Computing* (2003), 347–351, doi:10.1145/872035.872088 (not read).
-/

@[expose] public section

namespace MathlibExt.GameTheory.LocalConnection

open scoped NNReal ENNReal
open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Pure Nash equilibrium of the local connection game.** In the local connection game with
edge price $\alpha \ge 0$ on a finite vertex set, a profile $s$, in which each vertex $u$ buys
links to a set $s_u$ of other vertices, is a pure Nash equilibrium if no vertex $u$ can lower its
cost $\alpha |s_u| + \sum_v d(u, v)$ by replacing $s_u$ with another set of other vertices, the
other vertices' sets held fixed. Here $d$ is the distance in the graph formed by all the links
bought, infinite between vertices in different components.

Source: É. Tardos and T. Wexler, "Network Formation Games and the Potential Function Method", in
N. Nisan, T. Roughgarden, É. Tardos and V. V. Vazirani (eds.), *Algorithmic Game Theory*,
Cambridge University Press (2007), Chapter 19, doi:10.1017/CBO9780511800481.021 (published
version, not read), read as posted by É. Tardos, with its numbering: Section 19.2.1. -/
def IsNashEquilibrium (α : ℝ≥0) (s : Profile V) : Prop :=
  ∀ u (t : Strategy V u), playerCost α s u ≤ playerCost α (Function.update s u t) u

@[instance_reducible]
private def decBuys (s : Profile V) (u v : V) : Decidable (buys s u v) := by
  unfold buys
  infer_instance

attribute [local instance] decBuys

omit [Fintype V] in
-- The purchases after `u` gives up its link to `v`.
private theorem buys_update_erase_iff (s : Profile V) {u v : V} (hv : v ≠ u) (x y : V) :
    buys (Function.update s u ((s u).erase ⟨v, hv⟩)) x y ↔ buys s x y ∧ ¬ (x = u ∧ y = v) := by
  by_cases hx : x = u
  · subst hx
    simp only [buys, Function.update_self, Finset.mem_erase, ne_eq, Subtype.mk.injEq, true_and]
    constructor
    · rintro ⟨h, hne, hmem⟩
      exact ⟨⟨h, hmem⟩, hne⟩
    · rintro ⟨⟨h, hmem⟩, hne⟩
      exact ⟨h, hne, hmem⟩
  · simp only [buys, Function.update_of_ne hx, hx, false_and, not_false_eq_true, and_true]

omit [Fintype V] in
-- Giving up the link to `v` keeps every other link.
private theorem deleteEdges_le_network_update_erase (s : Profile V) {u v : V} (hv : v ≠ u) :
    (network s).deleteEdges {s(u, v)} ≤ network (Function.update s u ((s u).erase ⟨v, hv⟩)) := by
  intro x y hxy
  rw [deleteEdges_adj, Set.mem_singleton_iff, network_adj_iff] at hxy
  obtain ⟨hb, hne⟩ := hxy
  rw [network_adj_iff, buys_update_erase_iff, buys_update_erase_iff]
  rcases hb with h | h
  · exact Or.inl ⟨h, fun ⟨hx, hy⟩ => hne (by rw [hx, hy])⟩
  · exact Or.inr ⟨h, fun ⟨hy, hx⟩ => hne (by rw [hx, hy, Sym2.eq_swap])⟩

omit [Fintype V] in
-- If `v` also buys the link to `u`, giving it up from `u`'s side leaves the network unchanged.
private theorem network_update_erase_eq (s : Profile V) {u v : V} (hv : v ≠ u)
    (hvu : buys s v u) : network (Function.update s u ((s u).erase ⟨v, hv⟩)) = network s := by
  ext x y
  rw [network_adj_iff, network_adj_iff, buys_update_erase_iff, buys_update_erase_iff]
  constructor
  · rintro (⟨h, -⟩ | ⟨h, -⟩)
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h | h)
    · by_cases hc : x = u ∧ y = v
      · obtain ⟨rfl, rfl⟩ := hc
        exact Or.inr ⟨hvu, fun ⟨h1, _⟩ => hv h1⟩
      · exact Or.inl ⟨h, hc⟩
    · by_cases hc : y = u ∧ x = v
      · obtain ⟨rfl, rfl⟩ := hc
        exact Or.inl ⟨hvu, fun ⟨h1, _⟩ => hv h1⟩
      · exact Or.inr ⟨h, hc⟩

omit [DecidableEq V] in
private theorem distanceCost_anti {G H : SimpleGraph V} (h : G ≤ H) (u : V) :
    distanceCost H u ≤ distanceCost G u :=
  Finset.sum_le_sum fun _ _ => ENat.toENNReal_le.mpr (edist_anti h)

omit [DecidableEq V] in
private theorem distanceCost_ne_top {G : SimpleGraph V} (hG : G.Connected) (u : V) :
    distanceCost G u ≠ ⊤ :=
  ENNReal.sum_ne_top.mpr fun v _ =>
    ENat.toENNReal_ne_top.mpr (edist_ne_top_iff_reachable.mpr (hG.preconnected u v))

omit [DecidableEq V] in
private theorem coe_sum_enat (e : V → ℕ∞) : ((∑ w, e w : ℕ∞) : ℝ≥0∞) = ∑ w, (e w : ℝ≥0∞) :=
  map_sum ENat.toENNRealRingHom e univ

-- Deleting a link `uv` that is not a bridge raises `u`'s distance cost by at most `2d` per
-- vertex whose chosen first step is `v`.
private theorem distanceCost_deleteEdges_le {G : SimpleGraph V} (hG : G.Connected) {d : ℕ}
    (hd : ∀ x y, G.edist x y ≤ d) {u v : V} (huv : G.Adj u v) (hnb : ¬ G.IsBridge s(u, v))
    {f : V → V} (hf : ∀ w, w ≠ u → G.Adj u (f w) ∧ G.dist (f w) w + 1 = G.dist u w) :
    distanceCost (G.deleteEdges {s(u, v)}) u ≤
      distanceCost G u + 2 * d * (univ.filter fun w => w ≠ u ∧ f w = v).card := by
  have h := ENat.toENNReal_le.mpr (sum_edist_deleteEdges_le hG hd huv hnb hf)
  rw [ENat.toENNReal_add, coe_sum_enat, coe_sum_enat] at h
  simpa [distanceCost, ENat.toENNReal_mul] using h

-- At an equilibrium with a positive price, no link is bought by both endpoints.
private theorem not_buys_of_isNashEquilibrium {α : ℝ≥0} (hα : 0 < α) {s : Profile V}
    (hs : IsNashEquilibrium α s) (hG : (network s).Connected) {u v : V} (hv : v ≠ u)
    (huv : (⟨v, hv⟩ : {w // w ≠ u}) ∈ s u) : ¬ buys s v u := by
  intro hvu
  have h := hs u ((s u).erase ⟨v, hv⟩)
  rw [playerCost, playerCost, Function.update_self, network_update_erase_eq s hv hvu] at h
  have hcard := Finset.card_erase_add_one huv
  set c := ((s u).erase ⟨v, hv⟩).card
  set D := distanceCost (network s) u
  have hfin : (α : ℝ≥0∞) * c + D ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.natCast_ne_top c),
      distanceCost_ne_top hG u⟩
  rw [← hcard] at h
  push_cast at h
  have h2 : ((α : ℝ≥0∞) * c + D) + α ≤ ((α : ℝ≥0∞) * c + D) + 0 := by
    calc ((α : ℝ≥0∞) * c + D) + α = α * (c + 1) + D := by ring
      _ ≤ α * c + D := h
      _ = ((α : ℝ≥0∞) * c + D) + 0 := (add_zero _).symm
  have h3 := (ENNReal.add_le_add_iff_left hfin).mp h2
  exact absurd (ENNReal.coe_le_coe.mp (by simpa using h3)) (not_le.mpr hα)

-- At an equilibrium, the price is at most the cost of giving up a link that is not a bridge.
private theorem coe_le_of_isNashEquilibrium {α : ℝ≥0} {s : Profile V}
    (hs : IsNashEquilibrium α s) (hG : (network s).Connected) {d : ℕ}
    (hd : ∀ x y, (network s).edist x y ≤ d) {u v : V} (hv : v ≠ u)
    (huv : (⟨v, hv⟩ : {w // w ≠ u}) ∈ s u) (hnb : ¬ (network s).IsBridge s(u, v)) {f : V → V}
    (hf : ∀ w, w ≠ u →
      (network s).Adj u (f w) ∧ (network s).dist (f w) w + 1 = (network s).dist u w) :
    (α : ℝ≥0∞) ≤ 2 * d * (univ.filter fun w => w ≠ u ∧ f w = v).card := by
  have hadj : (network s).Adj u v := Or.inl ⟨hv, huv⟩
  have h := hs u ((s u).erase ⟨v, hv⟩)
  rw [playerCost, playerCost, Function.update_self] at h
  have hD := (distanceCost_anti (deleteEdges_le_network_update_erase s hv) u).trans
    (distanceCost_deleteEdges_le hG hd hadj hnb hf)
  have hcard := Finset.card_erase_add_one huv
  set c := ((s u).erase ⟨v, hv⟩).card
  set D := distanceCost (network s) u
  set K : ℝ≥0∞ := 2 * d * (univ.filter fun w => w ≠ u ∧ f w = v).card
  have hfin : (α : ℝ≥0∞) * c + D ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.natCast_ne_top c),
      distanceCost_ne_top hG u⟩
  rw [← hcard] at h
  push_cast at h
  have h2 : ((α : ℝ≥0∞) * c + D) + α ≤ ((α : ℝ≥0∞) * c + D) + K := by
    calc ((α : ℝ≥0∞) * c + D) + α = α * (c + 1) + D := by ring
      _ ≤ α * c + distanceCost (network (Function.update s u ((s u).erase ⟨v, hv⟩))) u := h
      _ ≤ α * c + (D + K) := by gcongr
      _ = ((α : ℝ≥0∞) * c + D) + K := by ring
  exact (ENNReal.add_le_add_iff_left hfin).mp h2

-- The number of purchases is the number of ordered pairs `(u, v)` with `u` buying `v`.
private theorem purchaseCount_eq_card (s : Profile V) :
    purchaseCount s = (univ.filter fun p : V × V => buys s p.1 p.2).card := by
  have h1 : ∀ u, (s u).card = (univ.filter fun v => buys s u v).card := by
    intro u
    rw [← Finset.card_map (Function.Embedding.subtype _)]
    congr 1
    ext v
    rw [Finset.mem_map, Finset.mem_filter]
    simp only [Function.Embedding.coe_subtype, Finset.mem_univ, true_and]
    unfold buys
    constructor
    · rintro ⟨⟨w, hw⟩, hmem, rfl⟩
      exact ⟨hw, hmem⟩
    · rintro ⟨hw, hmem⟩
      exact ⟨⟨v, hw⟩, hmem, rfl⟩
  rw [purchaseCount, Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [h1, Finset.card_filter]

private theorem card_filter_ne (u : V) :
    (univ.filter fun v : V => ¬ v = u).card = Fintype.card V - 1 := by
  have : (univ.filter fun v : V => ¬ v = u) = univ.erase u := by
    ext v
    simp
  rw [this, Finset.card_erase_of_mem (mem_univ u), card_univ]

-- The purchases of an equilibrium cost at most `α (n - 1) + 2 d n (n - 1)`.
private theorem coe_mul_purchaseCount_le {α : ℝ≥0} {s : Profile V}
    (hs : IsNashEquilibrium α s) (hG : (network s).Connected) {d : ℕ}
    (hd : ∀ x y, (network s).edist x y ≤ d) :
    (α : ℝ≥0∞) * purchaseCount s ≤
      α * (Fintype.card V - 1 : ℕ) + 2 * d * (Fintype.card V * (Fintype.card V - 1) : ℕ) := by
  classical
  choose f hf using fun u => hG.exists_adj_dist_add_one u
  set PS := univ.filter fun p : V × V => buys s p.1 p.2
  rw [purchaseCount_eq_card, ← Finset.card_filter_add_card_filter_not
    (p := fun p : V × V => (network s).IsBridge s(p.1, p.2)), Nat.cast_add, mul_add]
  apply add_le_add
  · -- the bridges
    by_cases hα0 : α = 0
    · rw [hα0]
      simp
    · have hα : 0 < α := pos_iff_ne_zero.mpr hα0
      gcongr
      have hle := hG.ncard_isBridge_add_one_le
      rw [Nat.card_eq_fintype_card] at hle
      have hinj : (PS.filter fun p : V × V => (network s).IsBridge s(p.1, p.2)).card ≤
          {e | e ∈ (network s).edgeSet ∧ (network s).IsBridge e}.ncard := by
        rw [← Set.ncard_coe_finset]
        refine Set.ncard_le_ncard_of_injOn (fun p : V × V => s(p.1, p.2)) ?_ ?_ (Set.toFinite _)
        · intro p hp
          simp only [Finset.coe_filter, PS, Finset.mem_filter, Finset.mem_univ, true_and,
            Set.mem_ofPred_eq] at hp
          exact ⟨Or.inl hp.1, hp.2⟩
        · intro p hp q hq hpq
          simp only [Finset.coe_filter, PS, Finset.mem_filter, Finset.mem_univ, true_and,
            Set.mem_ofPred_eq] at hp hq
          rcases Sym2.eq_iff.mp hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Prod.ext h1 h2
          · exfalso
            obtain ⟨hv, hmem⟩ := hp.1
            apply not_buys_of_isNashEquilibrium hα hs hG hv hmem
            rw [← h1, ← h2] at hq
            exact hq.1
      exact_mod_cast (by omega :
        (PS.filter fun p : V × V => (network s).IsBridge s(p.1, p.2)).card ≤ Fintype.card V - 1)
  · -- the links that are not bridges
    have hper : ∀ p ∈ PS.filter fun p : V × V => ¬ (network s).IsBridge s(p.1, p.2),
        (α : ℝ≥0∞) ≤ 2 * d * (univ.filter fun w => w ≠ p.1 ∧ f p.1 w = p.2).card := by
      intro p hp
      simp only [PS, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      obtain ⟨⟨hv, hmem⟩, hnb⟩ := hp
      exact coe_le_of_isNashEquilibrium hs hG hd hv hmem hnb (hf p.1)
    have hfib : ∀ u, ∑ v, (univ.filter fun w => w ≠ u ∧ f u w = v).card = Fintype.card V - 1 := by
      intro u
      rw [← card_filter_ne u, Finset.card_eq_sum_card_fiberwise
        (f := f u) (t := univ) (fun _ _ => mem_univ _)]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.filter_filter]
    calc (α : ℝ≥0∞) *
          ((PS.filter fun p : V × V => ¬ (network s).IsBridge s(p.1, p.2)).card : ℝ≥0∞)
        = ∑ p ∈ PS.filter fun p : V × V => ¬ (network s).IsBridge s(p.1, p.2), (α : ℝ≥0∞) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ p ∈ PS.filter fun p : V × V => ¬ (network s).IsBridge s(p.1, p.2),
            (2 * d * (univ.filter fun w => w ≠ p.1 ∧ f p.1 w = p.2).card : ℝ≥0∞) :=
          Finset.sum_le_sum hper
      _ ≤ ∑ p : V × V, (2 * d * (univ.filter fun w => w ≠ p.1 ∧ f p.1 w = p.2).card : ℝ≥0∞) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => bot_le
      _ = ∑ u, ∑ v, (2 * d * (univ.filter fun w => w ≠ u ∧ f u w = v).card : ℝ≥0∞) :=
          Fintype.sum_prod_type _
      _ = ∑ _u : V, (2 * d * (Fintype.card V - 1 : ℕ) : ℝ≥0∞) := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [← Finset.mul_sum, ← hfib u, Nat.cast_sum]
      _ = 2 * d * (Fintype.card V * (Fintype.card V - 1) : ℕ) := by
          rw [Finset.sum_const, card_univ, nsmul_eq_mul, Nat.cast_mul]
          ring

omit [DecidableEq V] in
-- The distances of a graph of diameter at most `d` sum to at most `d n (n - 1)`.
private theorem totalDistance_le {G : SimpleGraph V} {d : ℕ} (hd : ∀ x y, G.edist x y ≤ d) :
    totalDistance G ≤ d * (Fintype.card V * (Fintype.card V - 1) : ℕ) := by
  classical
  unfold totalDistance distanceCost
  calc ∑ u, ∑ v, ((G.edist u v : ℕ∞) : ℝ≥0∞)
      ≤ ∑ u : V, ∑ v : V, (if v = u then 0 else (d : ℝ≥0∞)) := by
        gcongr with u _ v _
        split_ifs with h
        · rw [h, edist_self]
          simp
        · have := ENat.toENNReal_le.mpr (hd u v)
          simpa using this
    _ = ∑ _u : V, ((Fintype.card V - 1 : ℕ) * (d : ℝ≥0∞)) := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul,
          card_filter_ne u]
    _ = d * (Fintype.card V * (Fintype.card V - 1) : ℕ) := by
        rw [Finset.sum_const, card_univ, nsmul_eq_mul, Nat.cast_mul]
        ring

omit [DecidableEq V] in
-- The links of a graph are at most its purchases.
private theorem card_edgeSet_le_purchaseCount (s : Profile V) :
    Nat.card (network s).edgeSet ≤ purchaseCount s := by
  classical
  rw [purchaseCount_eq_card, Nat.card_coe_set_eq]
  set PS := univ.filter fun p : V × V => buys s p.1 p.2
  have hsub : (network s).edgeSet ⊆ ((PS.image fun p : V × V => s(p.1, p.2) : Finset (Sym2 V)) :
      Set (Sym2 V)) := by
    intro e he
    induction e using Sym2.ind with
    | h x y =>
      rw [mem_edgeSet, network_adj_iff] at he
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, PS, Finset.mem_filter,
        Finset.mem_univ, true_and]
      rcases he with h | h
      · exact ⟨(x, y), h, rfl⟩
      · exact ⟨(y, x), h, Sym2.eq_swap⟩
  calc (network s).edgeSet.ncard
      ≤ ((PS.image fun p : V × V => s(p.1, p.2) : Finset (Sym2 V)) : Set (Sym2 V)).ncard :=
        Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = (PS.image fun p : V × V => s(p.1, p.2)).card := Set.ncard_coe_finset _
    _ ≤ PS.card := Finset.card_image_le

omit [DecidableEq V] in
-- Every profile whose graph is connected costs at least `α (n - 1) + n (n - 1)`.
private theorem le_socialCost_of_connected (α : ℝ≥0) (s : Profile V)
    (hconn : (network s).Connected) :
    (α : ℝ≥0∞) * (Fintype.card V - 1 : ℕ) + (Fintype.card V * (Fintype.card V - 1) : ℕ) ≤
      socialCost α s := by
  classical
  rw [socialCost_eq]
  gcongr
  · have h1 := hconn.card_vert_le_card_edgeSet_add_one
    have h2 := card_edgeSet_le_purchaseCount s
    rw [Nat.card_eq_fintype_card] at h1
    exact_mod_cast (by omega : Fintype.card V - 1 ≤ purchaseCount s)
  · unfold totalDistance distanceCost
    calc ((Fintype.card V * (Fintype.card V - 1) : ℕ) : ℝ≥0∞)
        = ∑ _u : V, ((Fintype.card V - 1 : ℕ) : ℝ≥0∞) := by
          rw [Finset.sum_const, card_univ, nsmul_eq_mul, Nat.cast_mul]
      _ = ∑ u : V, ∑ v : V, (if v = u then 0 else (1 : ℝ≥0∞)) := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul,
            card_filter_ne u, mul_one]
      _ ≤ ∑ u, ∑ v, (((network s).edist u v : ℕ∞) : ℝ≥0∞) := by
          gcongr with u _ v _
          split_ifs with h
          · exact bot_le
          · have h1 : (1 : ℕ∞) ≤ (network s).edist u v :=
              Order.one_le_iff_pos.mpr (edist_pos_of_ne (Ne.symm h))
            have := ENat.toENNReal_le.mpr h1
            simpa using this

omit [DecidableEq V] in
-- A profile whose graph is disconnected costs `∞`.
private theorem socialCost_eq_top_of_not_connected [Nonempty V] (α : ℝ≥0) (s : Profile V)
    (hconn : ¬ (network s).Connected) : socialCost α s = ⊤ := by
  have hpre : ¬ (network s).Preconnected := fun h => hconn ⟨h⟩
  simp only [Preconnected, not_forall] at hpre
  obtain ⟨u, v, huv⟩ := hpre
  rw [socialCost_eq]
  simp only [totalDistance, distanceCost]
  have : ∑ u, ∑ v, (((network s).edist u v : ℕ∞) : ℝ≥0∞) = ⊤ := by
    refine ENNReal.sum_eq_top.mpr ⟨u, mem_univ _, ENNReal.sum_eq_top.mpr ⟨v, mem_univ _, ?_⟩⟩
    rw [edist_eq_top_of_not_reachable huv]
    rfl
  rw [this, add_top]

/-- **Social cost of a diameter-$d$ equilibrium is at most $3d$ times optimal.** In the local
connection game with edge price $\alpha \ge 0$ on a finite vertex set, let $s$ be a pure Nash
equilibrium whose graph has diameter at most $d$. For every profile $s'$, the social cost of $s$
is at most $3d$ times the social cost of $s'$, both in the extended nonnegative reals, where a
profile whose graph is disconnected has infinite social cost.

Here each vertex $u$ buys links to a set $s_u$ of other vertices; two vertices are adjacent in
the graph of $s$ if either buys the link to the other; vertex $u$ pays
$\alpha |s_u| + \sum_v d(u, v)$, where $d$ is the distance in that graph, infinite between
vertices in different components; the social cost of $s$ is the sum of the vertices' costs; and
$s$ is a pure Nash equilibrium if no vertex lowers its cost by changing its own set, the other
sets held fixed.

Source's version: the source shows that the social cost of an equilibrium whose graph has
diameter $d$ exceeds the least social cost by a factor of order $d$; its proof bounds the
distances by $d$ times the least cost, the bridges by the least cost, and the other edges by a
constant times $d n^2$.

Source: derived here, for Lemma 19.4 of É. Tardos and T. Wexler, "Network Formation Games and the
Potential Function Method", in N. Nisan, T. Roughgarden, É. Tardos and V. V. Vazirani (eds.),
*Algorithmic Game Theory*, Cambridge University Press (2007), Chapter 19,
doi:10.1017/CBO9780511800481.021 (published version, not read), read as posted by É. Tardos,
with its numbering: Section 19.2.3, Lemma 19.4 and its proof, which is stated there with the
factor $O(d)$.

Source: A. Fabrikant, A. Luthra, E. Maneva, C. H. Papadimitriou and S. Shenker, "On a network
creation game", *Proceedings of the Twenty-Second Annual Symposium on Principles of Distributed
Computing* (2003), 347–351, doi:10.1145/872035.872088 (not read). -/
theorem socialCost_le_three_mul_of_isNashEquilibrium {α : ℝ≥0} {s : Profile V}
    (hs : IsNashEquilibrium α s) {d : ℕ} (hd : (network s).ediam ≤ d) (s' : Profile V) :
    socialCost α s ≤ 3 * d * socialCost α s' := by
  have hd' : ∀ x y, (network s).edist x y ≤ d := ediam_le_iff.mp hd
  rcases Nat.eq_zero_or_pos d with rfl | hd0
  · -- with `d = 0` there is at most one vertex, and the equilibrium costs nothing
    have hsub : ∀ x y : V, x = y := fun x y => by simpa using hd' x y
    have hP : purchaseCount s = 0 := by
      refine Finset.sum_eq_zero fun u _ => Finset.card_eq_zero.mpr
        (Finset.eq_empty_of_forall_notMem fun w _ => w.2 (hsub w.1 u))
    have hT : totalDistance (network s) = 0 := by
      refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
      rw [hsub u v, edist_self]
      exact ENat.toENNReal_zero
    rw [socialCost_eq, hP, hT]
    simp
  · cases isEmpty_or_nonempty V with
    | inl hV =>
      have : socialCost α s = 0 := Finset.sum_of_isEmpty _
      rw [this]
      exact bot_le
    | inr hV =>
      have hG : (network s).Connected := ⟨fun x y =>
        reachable_of_edist_ne_top (ne_top_of_le_ne_top (ENat.natCast_ne_top d) (hd' x y))⟩
      have hup : socialCost α s ≤ α * (Fintype.card V - 1 : ℕ) +
          3 * d * (Fintype.card V * (Fintype.card V - 1) : ℕ) := by
        rw [socialCost_eq]
        calc (α : ℝ≥0∞) * purchaseCount s + totalDistance (network s)
            ≤ (α * (Fintype.card V - 1 : ℕ) +
                2 * d * (Fintype.card V * (Fintype.card V - 1) : ℕ)) +
              d * (Fintype.card V * (Fintype.card V - 1) : ℕ) :=
              add_le_add (coe_mul_purchaseCount_le hs hG hd') (totalDistance_le hd')
          _ = α * (Fintype.card V - 1 : ℕ) +
              3 * d * (Fintype.card V * (Fintype.card V - 1) : ℕ) := by ring
      by_cases hconn : (network s').Connected
      · have h3d : (1 : ℝ≥0∞) ≤ 3 * d := by
          have : (1 : ℕ) ≤ 3 * d := by omega
          exact_mod_cast this
        calc socialCost α s
            ≤ α * (Fintype.card V - 1 : ℕ) +
              3 * d * (Fintype.card V * (Fintype.card V - 1) : ℕ) := hup
          _ ≤ 3 * d * (α * (Fintype.card V - 1 : ℕ)) +
              3 * d * (Fintype.card V * (Fintype.card V - 1) : ℕ) :=
              add_le_add (le_mul_of_one_le_left bot_le h3d) le_rfl
          _ = 3 * d * (α * (Fintype.card V - 1 : ℕ) +
              (Fintype.card V * (Fintype.card V - 1) : ℕ)) := by ring
          _ ≤ 3 * d * socialCost α s' := by
              gcongr
              exact le_socialCost_of_connected α s' hconn
      · rw [socialCost_eq_top_of_not_connected α s' hconn,
          ENNReal.mul_top (by positivity)]
        exact le_top

end MathlibExt.GameTheory.LocalConnection
