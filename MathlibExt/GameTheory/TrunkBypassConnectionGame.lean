/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.FairConnectionGame
public import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The best Nash equilibrium need not minimize the potential

Three players connect their own sources to a common sink. Each player can take its own bypass,
an edge of cost `6/5` straight to the sink, or its own access edge, of cost `0`, to a hub, and
then the trunk, of cost `2`, from the hub to the sink. The edge costs are shared equally among
the players using them.

When all three players use the trunk, the network costs `2`, the least possible, and the
profile is a pure Nash equilibrium whose Rosenthal potential is `2 H(3) = 11/3`. When all three
take their bypasses, the network costs `18/5`; this profile is also a pure Nash equilibrium, and
it is the only profile minimizing the potential, whose value there is `18/5 < 11/3`.

## Main results

* `bestNash_not_potentialMinimizer`: the two profiles and their properties.

The game is the helper `game`, with its vertices `Vertex` and edges `Edge` (and `edgeEquiv`,
which lists the edges); `trunkRoute` and `bypassRoute` are the players' two routes
(`eq_trunkRoute_or_eq_bypassRoute`, `trunkRoute_ne_bypassRoute`), `allTrunk` and `allBypass` the
two profiles, `congestion` the game as a congestion game and `trunkUsers` the players on the trunk,
with `cost_eq`, `networkCost_eq` and `potential_eq` giving the costs and the potential. Each has a
`--` comment.

## Implementation notes

The edges are directed, so that each player has exactly two simple routes
(`eq_trunkRoute_or_eq_bypassRoute`). With `k` players on the trunk, a profile's network cost is
`2 [k > 0] + (6/5)(3 - k)` and its potential `2 H(k) + (6/5)(3 - k)`, which takes the values
`18/5`, `22/5`, `21/5` and `11/3` for `k = 0, 1, 2, 3`.

## References

* Éva Tardos and Tom Wexler, *Network Formation Games and the Potential Function Method*, in
  N. Nisan, T. Roughgarden, É. Tardos and V. V. Vazirani (eds.), *Algorithmic Game Theory*,
  Cambridge University Press, 2007, Chapter 19, §19.3 and Exercise 19.14.
-/

@[expose] public section

namespace MathlibExt.GameTheory.FairConnection.TrunkBypass

open Finset PotentialGame

-- The vertices: the players' sources, the hub where the trunk starts, and the common sink.
@[nolint docBlame]
inductive Vertex
  | src (i : Fin 3)
  | hub
  | sink
  deriving DecidableEq

-- The edges: the players' access edges to the hub, their bypasses to the sink, and the trunk.
@[nolint docBlame]
inductive Edge
  | access (i : Fin 3)
  | bypass (i : Fin 3)
  | trunk
  deriving DecidableEq

-- The edges as `Fin 3 ⊕ Fin 3 ⊕ Unit`.
@[nolint docBlame]
def edgeEquiv : Edge ≃ Fin 3 ⊕ Fin 3 ⊕ Unit where
  toFun e := match e with
    | .access i => .inl i
    | .bypass i => .inr (.inl i)
    | .trunk => .inr (.inr ())
  invFun x := match x with
    | .inl i => .access i
    | .inr (.inl i) => .bypass i
    | .inr (.inr _) => .trunk
  left_inv e := by cases e <;> rfl
  right_inv x := by rcases x with i | i | ⟨⟩ <;> rfl

-- There are finitely many edges.
instance : Fintype Edge := Fintype.ofEquiv _ edgeEquiv.symm

-- The game: directed edges, access edges of cost `0`, bypasses of cost `6/5` and the trunk of
-- cost `2`; player `i` connects its source to the sink.
@[nolint docBlame]
noncomputable def game : Game (Fin 3) Vertex Edge where
  tail e := match e with
    | .access i => .src i
    | .bypass i => .src i
    | .trunk => .hub
  head e := match e with
    | .access _ => .hub
    | .bypass _ => .sink
    | .trunk => .sink
  bidirectional _ := false
  edgeCost e := match e with
    | .access _ => 0
    | .bypass _ => 6 / 5
    | .trunk => 2
  edgeCost_nonneg e := by cases e <;> norm_num
  source i := .src i
  sink _ := .sink

private theorem allows_iff {e : Edge} {u v : Vertex} :
    game.Allows e u v ↔ u = game.tail e ∧ v = game.head e := by
  simp [Game.Allows, game]

-- The route through the player's access edge, the hub and the trunk.
@[nolint docBlame]
def trunkRoute (i : Fin 3) : game.Strategy i :=
  ⟨[(.access i, .hub), (.trunk, .sink)], by simp only [Game.IsWalk, allows_iff]; simp [game],
    by simp [game]⟩

-- The route along the player's bypass.
@[nolint docBlame]
def bypassRoute (i : Fin 3) : game.Strategy i :=
  ⟨[(.bypass i, .sink)], by simp only [Game.IsWalk, allows_iff]; simp [game], by simp [game]⟩

-- All players use the trunk.
@[nolint docBlame]
def allTrunk : game.Profile := trunkRoute

-- All players take their bypasses.
@[nolint docBlame]
def allBypass : game.Profile := bypassRoute

-- The two routes differ.
theorem trunkRoute_ne_bypassRoute (i : Fin 3) : trunkRoute i ≠ bypassRoute i := by
  intro h
  have := congrArg Subtype.val h
  simp [trunkRoute, bypassRoute] at this

-- No edge leaves the sink.
private theorem not_allows_sink (e : Edge) (w : Vertex) : ¬game.Allows e .sink w := by
  rw [allows_iff]
  cases e <;> simp [game]

private theorem eq_nil_of_isWalk_sink {l : List (Edge × Vertex)} (h : game.IsWalk .sink l .sink) :
    l = [] := by
  rcases l with _ | ⟨⟨e, w⟩, l⟩
  · rfl
  · exact absurd h.1 (not_allows_sink e w)

-- Each player has exactly two routes.
theorem eq_trunkRoute_or_eq_bypassRoute {i : Fin 3} (p : game.Strategy i) :
    p = trunkRoute i ∨ p = bypassRoute i := by
  obtain ⟨l, hw, -⟩ := p
  rcases l with _ | ⟨⟨e, w⟩, l⟩
  · simp [Game.IsWalk, game] at hw
  · obtain ⟨he, hw⟩ := hw
    rw [allows_iff] at he
    cases e with
    | access j =>
      obtain ⟨hj, rfl⟩ := he
      simp only [game, Vertex.src.injEq] at hj
      subst hj
      rcases l with _ | ⟨⟨e', w'⟩, l⟩
      · simp [Game.IsWalk, game] at hw
      · obtain ⟨he', hw'⟩ := hw
        rw [allows_iff] at he'
        cases e' with
        | access k => simp [game] at he'
        | bypass k => simp [game] at he'
        | trunk =>
          obtain ⟨-, rfl⟩ := he'
          left
          apply Subtype.ext
          change _ :: _ :: l = _
          rw [eq_nil_of_isWalk_sink hw']
          rfl
    | bypass j =>
      obtain ⟨hj, rfl⟩ := he
      simp only [game, Vertex.src.injEq] at hj
      subst hj
      right
      apply Subtype.ext
      change _ :: l = _
      rw [eq_nil_of_isWalk_sink hw]
      rfl
    | trunk => simp [game] at he

-- The game as a congestion game, with the delay of an edge its cost divided by its load.
@[nolint docBlame]
noncomputable abbrev congestion : CongestionGame (Fin 3) Edge game.Strategy :=
  game.toFairCostSharing.toCongestionGame

-- Routes have decidable equality.
instance (i : Fin 3) : DecidableEq (game.Strategy i) := by
  unfold Game.Strategy
  infer_instance

-- The players on the trunk.
@[nolint docBlame]
def trunkUsers (t : game.Profile) : Finset (Fin 3) := univ.filter fun i => t i = trunkRoute i

private theorem routeEdges_trunkRoute (i : Fin 3) :
    game.routeEdges (trunkRoute i) = {.access i, .trunk} := by
  simp [Game.routeEdges, trunkRoute]

private theorem routeEdges_bypassRoute (i : Fin 3) :
    game.routeEdges (bypassRoute i) = {.bypass i} := by
  simp [Game.routeEdges, bypassRoute]

private theorem mem_routeEdges_iff {i : Fin 3} (p : game.Strategy i) (e : Edge) :
    e ∈ game.routeEdges p ↔
      (p = trunkRoute i ∧ (e = .access i ∨ e = .trunk)) ∨ (p ≠ trunkRoute i ∧ e = .bypass i) := by
  rcases eq_trunkRoute_or_eq_bypassRoute p with rfl | rfl
  · simp [routeEdges_trunkRoute]
  · simp [routeEdges_bypassRoute, (trunkRoute_ne_bypassRoute i).symm]

private theorem load_trunk (t : game.Profile) : congestion.load t .trunk = #(trunkUsers t) := by
  change #(univ.filter fun j => Edge.trunk ∈ game.routeEdges (t j)) = _
  congr 1
  ext j
  simp [trunkUsers, mem_routeEdges_iff]

private theorem load_access (t : game.Profile) (i : Fin 3) :
    congestion.load t (.access i) = if t i = trunkRoute i then 1 else 0 := by
  have hs : (univ.filter fun j => Edge.access i ∈ game.routeEdges (t j)) =
      if t i = trunkRoute i then {i} else ∅ := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_routeEdges_iff]
    by_cases hj : j = i
    · subst hj
      split_ifs with h <;> simp [h]
    · have hij : i ≠ j := Ne.symm hj
      split_ifs <;> simp [hj, hij]
  change #(univ.filter fun j => Edge.access i ∈ game.routeEdges (t j)) = _
  rw [hs]
  split_ifs <;> simp

private theorem load_bypass (t : game.Profile) (i : Fin 3) :
    congestion.load t (.bypass i) = if t i = trunkRoute i then 0 else 1 := by
  have hs : (univ.filter fun j => Edge.bypass i ∈ game.routeEdges (t j)) =
      if t i = trunkRoute i then ∅ else {i} := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_routeEdges_iff]
    by_cases hj : j = i
    · subst hj
      split_ifs with h <;> simp [h]
    · have hij : i ≠ j := Ne.symm hj
      split_ifs <;> simp [hj, hij]
  change #(univ.filter fun j => Edge.bypass i ∈ game.routeEdges (t j)) = _
  rw [hs]
  split_ifs <;> simp

-- A player pays `2/k` on the trunk, with `k` players there, and `6/5` on its bypass.
theorem cost_eq (t : game.Profile) (i : Fin 3) :
    congestion.cost i t = if t i = trunkRoute i then (2 : ℝ) / #(trunkUsers t) else 6 / 5 := by
  rcases eq_trunkRoute_or_eq_bypassRoute (t i) with h | h
  · have hn : congestion.cost i t = ∑ e ∈ game.routeEdges (t i),
        game.edgeCost e / congestion.load t e := rfl
    rw [hn, h, routeEdges_trunkRoute, sum_pair (by simp), load_access, load_trunk, ite_eq_left h,
      ite_eq_left rfl]
    simp [game]
  · have hn : congestion.cost i t = ∑ e ∈ game.routeEdges (t i),
        game.edgeCost e / congestion.load t e := rfl
    have hne : t i ≠ trunkRoute i := h ▸ (trunkRoute_ne_bypassRoute i).symm
    rw [hn, h, routeEdges_bypassRoute, sum_singleton, load_bypass, ite_eq_right hne,
      ite_eq_right (trunkRoute_ne_bypassRoute i).symm]
    simp [game]

private theorem sum_edge (f : Edge → ℝ) :
    ∑ e, f e = ∑ i, f (.access i) + ∑ i, f (.bypass i) + f .trunk := by
  rw [← edgeEquiv.symm.sum_comp]
  simp [Fintype.sum_sum_type, edgeEquiv, add_assoc]

private theorem sum_ite_trunk (t : game.Profile) (c : ℝ) :
    ∑ i, (if t i = trunkRoute i then 0 else c) = c * (3 - #(trunkUsers t)) := by
  rw [sum_ite, sum_const_zero, zero_add, sum_const, nsmul_eq_mul, mul_comm]
  congr 1
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin 3)))
    (p := fun i => t i = trunkRoute i)
  simp only [card_univ, Fintype.card_fin] at h
  rw [trunkUsers, eq_sub_iff_add_eq]
  exact_mod_cast (by omega : #(univ.filter fun i => ¬t i = trunkRoute i) +
    #(univ.filter fun i => t i = trunkRoute i) = 3)

-- The network cost with `k` players on the trunk: `2 [k > 0] + (6/5)(3 - k)`.
theorem networkCost_eq (t : game.Profile) :
    game.toFairCostSharing.networkCost t =
      (if 0 < #(trunkUsers t) then 2 else 0) + 6 / 5 * (3 - #(trunkUsers t)) := by
  have hn : game.toFairCostSharing.networkCost t =
      ∑ e, if 0 < congestion.load t e then game.edgeCost e else 0 := by
    rw [FairCostSharing.networkCost, sum_filter]
    rfl
  rw [hn, sum_edge]
  simp only [load_access, load_bypass, load_trunk]
  have h1 : ∑ i, (if 0 < (if t i = trunkRoute i then 1 else 0) then game.edgeCost (.access i)
      else 0) = 0 := sum_eq_zero fun i _ => by split_ifs <;> simp [game]
  have h2 : ∑ i, (if 0 < (if t i = trunkRoute i then 0 else 1) then game.edgeCost (.bypass i)
      else 0) = ∑ i, (if t i = trunkRoute i then 0 else 6 / 5) :=
    sum_congr rfl fun i _ => by split_ifs <;> simp_all [game]
  rw [h1, h2, sum_ite_trunk]
  simp only [game]
  ring

private theorem harmonic_zero' : (harmonic 0 : ℝ) = 0 := by simp

private theorem harmonic_one' : (harmonic 1 : ℝ) = 1 := by simp [harmonic]

-- The potential with `k` players on the trunk: `2 H(k) + (6/5)(3 - k)`.
theorem potential_eq (t : game.Profile) :
    congestion.potential t =
      2 * (harmonic #(trunkUsers t) : ℝ) + 6 / 5 * (3 - #(trunkUsers t)) := by
  rw [congestion, FairCostSharing.potential_eq, sum_edge]
  change ∑ i, game.edgeCost (.access i) * (harmonic (congestion.load t (.access i)) : ℝ) +
    ∑ i, game.edgeCost (.bypass i) * (harmonic (congestion.load t (.bypass i)) : ℝ) +
      game.edgeCost .trunk * (harmonic (congestion.load t .trunk) : ℝ) = _
  simp only [load_access, load_bypass, load_trunk]
  have h1 : ∑ i, game.edgeCost (.access i) *
      (harmonic (if t i = trunkRoute i then 1 else 0) : ℝ) = 0 :=
    sum_eq_zero fun i _ => by simp [game]
  have h2 : ∑ i, game.edgeCost (.bypass i) *
      (harmonic (if t i = trunkRoute i then 0 else 1) : ℝ) =
        ∑ i, (if t i = trunkRoute i then 0 else 6 / 5) :=
    sum_congr rfl fun i _ => by split_ifs <;> simp [game]
  rw [h1, h2, sum_ite_trunk]
  simp only [game]
  ring

private theorem card_trunkUsers_le (t : game.Profile) : #(trunkUsers t) ≤ 3 := by
  have := card_filter_le (univ : Finset (Fin 3)) fun i => t i = trunkRoute i
  rwa [card_univ, Fintype.card_fin] at this

private theorem trunkUsers_allTrunk : trunkUsers allTrunk = univ := by
  simp [trunkUsers, allTrunk]

private theorem trunkUsers_allBypass : trunkUsers allBypass = ∅ := by
  simp [trunkUsers, allBypass, (trunkRoute_ne_bypassRoute _).symm]

private theorem eq_allTrunk {t : game.Profile} (h : #(trunkUsers t) = 3) : t = allTrunk := by
  have h' : trunkUsers t = univ := eq_univ_of_card _ (by simpa using h)
  funext i
  have := mem_univ i
  rw [← h', trunkUsers, mem_filter] at this
  exact this.2

private theorem eq_allBypass {t : game.Profile} (h : #(trunkUsers t) = 0) : t = allBypass := by
  rw [card_eq_zero, trunkUsers, filter_eq_empty_iff] at h
  funext i
  exact (eq_trunkRoute_or_eq_bypassRoute (t i)).resolve_left (h (mem_univ i))

private theorem harmonic_two' : (harmonic 2 : ℝ) = 3 / 2 := by
  simp [harmonic, Finset.sum_range_succ]
  norm_num

private theorem harmonic_three' : (harmonic 3 : ℝ) = 11 / 6 := by
  simp [harmonic, Finset.sum_range_succ]
  norm_num

/-- **The best Nash equilibrium need not minimize the potential.** Consider the three-player
fair connection game on a network of directed edges with one sink: each player can take its own
bypass, an edge of cost $6/5$ from its source to the sink, or its own access edge, of cost $0$,
from its source to a hub, followed by the shared trunk, of cost $2$, from the hub to the sink;
each edge's cost is split equally among its users. Then
1. the profile in which every player uses the trunk is the unique socially optimal profile, of
   cost $2$; it is a pure Nash equilibrium, and its Rosenthal potential is $11/3$;
2. the profile in which every player takes its bypass is a pure Nash equilibrium of cost
   $18/5$, and it is the unique minimizer of the Rosenthal potential.

Here the cost of a profile is the total cost of the edges it uses, and the Rosenthal potential
of a profile is $\sum_e c_e H(n_e)$, where $n_e$ is the number of players using the edge $e$.

Source's version: Tardos and Wexler distinguish selecting an equilibrium by potential from selecting
one by social cost (§19.3.3). Exercise 19.14 asks the reader to separate these choices in a network
with shared edge costs. The three-player network realises the example on the ATLAS card “Atomic
congestion efficiency”; the exercise specifies neither the graph nor its edge costs.

Source: Éva Tardos and Tom Wexler, "Network Formation Games and the Potential Function Method",
in N. Nisan, T. Roughgarden, É. Tardos and V. V. Vazirani (eds.), *Algorithmic Game Theory*,
Cambridge University Press, 2007, Chapter 19, §19.3 and Exercise 19.14 (read in the chapter as
posted by É. Tardos at Cornell University). -/
theorem bestNash_not_potentialMinimizer :
    (∀ t, game.toFairCostSharing.networkCost allTrunk ≤ game.toFairCostSharing.networkCost t) ∧
    (∀ t, game.toFairCostSharing.networkCost t ≤ game.toFairCostSharing.networkCost allTrunk →
      t = allTrunk) ∧
    IsPureNash congestion.cost allTrunk ∧
    game.toFairCostSharing.networkCost allTrunk = 2 ∧ congestion.potential allTrunk = 11 / 3 ∧
    IsPureNash congestion.cost allBypass ∧ game.toFairCostSharing.networkCost allBypass = 18 / 5 ∧
    (∀ t, congestion.potential allBypass ≤ congestion.potential t) ∧
    (∀ t, congestion.potential t ≤ congestion.potential allBypass → t = allBypass) := by
  have hT : #(trunkUsers allTrunk) = 3 := by simp [trunkUsers_allTrunk]
  have hB : #(trunkUsers allBypass) = 0 := by simp [trunkUsers_allBypass]
  have hcT : game.toFairCostSharing.networkCost allTrunk = 2 := by
    rw [networkCost_eq, hT]
    norm_num
  have hcB : game.toFairCostSharing.networkCost allBypass = 18 / 5 := by
    rw [networkCost_eq, hB]
    norm_num
  have hpB : congestion.potential allBypass = 18 / 5 := by
    rw [potential_eq, hB]
    simp
    norm_num
  -- the network cost and the potential of every profile, by its number of trunk users
  have hcost : ∀ t, game.toFairCostSharing.networkCost t = 2 ∨
      3 < game.toFairCostSharing.networkCost t ∧ #(trunkUsers t) ≠ 3 := by
    intro t
    have hle := card_trunkUsers_le t
    rw [networkCost_eq]
    interval_cases h : #(trunkUsers t) <;> norm_num
  have hpot : ∀ t, congestion.potential t = 18 / 5 ∨
      18 / 5 < congestion.potential t ∧ #(trunkUsers t) ≠ 0 := by
    intro t
    have hle := card_trunkUsers_le t
    rw [potential_eq]
    interval_cases h : #(trunkUsers t)
    · left
      simp
      norm_num
    · right
      simp only [Nat.cast_one, harmonic_one']
      norm_num
    · right
      simp only [Nat.cast_ofNat, harmonic_two']
      norm_num
    · right
      simp only [Nat.cast_ofNat, harmonic_three']
      norm_num
  refine ⟨fun t => ?_, fun t ht => ?_, fun i a => ?_, hcT, ?_, fun i a => ?_, hcB, fun t => ?_,
    fun t ht => ?_⟩
  · rcases hcost t with h | ⟨h, -⟩ <;> linarith
  · rcases hcost t with h | ⟨h, hne⟩
    · -- a profile of cost `2` has all players on the trunk
      have hle := card_trunkUsers_le t
      rw [networkCost_eq] at h
      refine eq_allTrunk ?_
      interval_cases hk : #(trunkUsers t)
      all_goals first | rfl | norm_num at h
    · linarith
  · rcases eq_trunkRoute_or_eq_bypassRoute a with rfl | rfl
    · simp [allTrunk]
    · rw [cost_eq, cost_eq, Function.update_self, ite_eq_right (trunkRoute_ne_bypassRoute i).symm,
        allTrunk, ite_eq_left rfl, ← allTrunk, hT]
      norm_num
  · rw [potential_eq, hT]
    simp only [Nat.cast_ofNat, harmonic_three']
    norm_num
  · rcases eq_trunkRoute_or_eq_bypassRoute a with rfl | rfl
    · have h1 : trunkUsers (Function.update allBypass i (trunkRoute i)) = {i} := by
        ext j
        by_cases hj : j = i
        · subst hj
          simp [trunkUsers]
        · simp only [trunkUsers, mem_filter, mem_univ, true_and, mem_singleton, hj, iff_false]
          rw [Function.update_of_ne hj]
          exact (trunkRoute_ne_bypassRoute j).symm
      rw [cost_eq, cost_eq, Function.update_self, ite_eq_left rfl, h1, allBypass,
        ite_eq_right (trunkRoute_ne_bypassRoute i).symm]
      norm_num
    · simp [allBypass]
  · rcases hpot t with h | ⟨h, -⟩ <;> linarith
  · rcases hpot t with h | ⟨h, hne⟩
    · refine eq_allBypass ?_
      have hle := card_trunkUsers_le t
      rw [potential_eq] at h
      interval_cases hk : #(trunkUsers t)
      · rfl
      · simp only [Nat.cast_one, harmonic_one'] at h
        norm_num at h
      · simp only [Nat.cast_ofNat, harmonic_two'] at h
        norm_num at h
      · simp only [Nat.cast_ofNat, harmonic_three'] at h
        norm_num at h
    · linarith

end MathlibExt.GameTheory.FairConnection.TrunkBypass
