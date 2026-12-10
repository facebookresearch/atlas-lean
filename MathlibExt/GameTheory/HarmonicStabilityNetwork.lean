/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GameTheory.FairConnectionGame
public import MathlibExt.GameTheory.PriceOfAnarchy
public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.Basic.NNReal.Defs
public import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import MathlibExt.GameTheory.FairCostSharingComputations

/-!
# The `H_k` price of stability is tight

`k` players share a sink. Each player can take its own bypass, of cost `1 / (i + 1)` for the
player `i : Fin k`, straight to the sink, or its own feeder, of cost `0`, to a hub and then the
trunk, of cost `1 + ε`, from the hub to the sink. The edge costs are shared equally among the
players using them. In the directed network the unique pure Nash equilibrium, for `ε > 0`, has
every player on its bypass and costs the harmonic number `H_k`, while the optimum costs
`1 + ε`, so the bound `H_k` on the price of stability of fair connection games is tight. In the
undirected network every player can reach the cheapest bypass through the hub, and the price of
stability is `1`.

## Main results

* `harmonic_priceOfStability_tight`: the network's size, its unique pure Nash equilibrium for
  `ε > 0`, its two pure Nash equilibria for `ε = 0`, and the undirected network's price of
  stability.

The network is the helper `game`, with its vertices `Vertex` and edges `Edge` (and
`vertexEquiv` and `edgeEquiv`, which list them), and `cost` gives the players' costs.
`bypassRoute`, `trunkRoute` and `detourRoute` are the routes the theorem uses, and `allBypass`,
`allTrunk` and `viaBypass` its profiles. Each has a `--` comment.

## Implementation notes

In the directed network each player has exactly two routes, its bypass and its feeder followed
by the trunk. If some players use the trunk, the one of largest index `i` shares it with at most
`i + 1` players, so it pays at least `(1 + ε) / (i + 1)`, more than its bypass, `1 / (i + 1)`,
when `ε > 0`: in a pure Nash equilibrium nobody uses the trunk.

In the undirected network every route enters the sink through the trunk or a bypass, an edge of
cost at least `1 / k` shared by at most `k` players, so every player pays at least `1 / k²` at
every profile. When all players use the bypass of the last player, each pays exactly `1 / k²`,
and the network costs `1 / k`, the least possible.

## References

* T. Roughgarden and É. Tardos, *Introduction to the Inefficiency of Equilibria*, in
  *Algorithmic Game Theory*, Cambridge University Press, 2007, Chapter 17, read as posted by
  É. Tardos at Cornell University: Example 17.3 and Exercise 17.2.
* É. Tardos and T. Wexler, *Network Formation Games and the Potential Function Method*, in
  *Algorithmic Game Theory*, Cambridge University Press, 2007, Chapter 19, read as posted by
  É. Tardos at Cornell University: §19.3.1, Figure 19.3(b) and Open Problems.
* E. Anshelevich, A. Dasgupta, J. Kleinberg, É. Tardos, T. Wexler and T. Roughgarden, *The Price
  of Stability for Network Design with Fair Cost Allocation*, SIAM Journal on Computing 38(4)
  (2008), 1602–1623 (not read).
-/

@[expose] public section

namespace MathlibExt.GameTheory.FairConnection.HarmonicNetwork

open Finset PotentialGame NNReal

-- The vertices: the players' sources, the hub and the common sink.
inductive Vertex (k : ℕ)
  | src (i : Fin k)
  | hub
  | sink
  deriving DecidableEq

-- The vertices as `Fin k ⊕ Fin 2`.
def vertexEquiv (k : ℕ) : Vertex k ≃ Fin k ⊕ Fin 2 where
  toFun v := match v with
    | .src i => .inl i
    | .hub => .inr 0
    | .sink => .inr 1
  invFun x := match x with
    | .inl i => .src i
    | .inr 0 => .hub
    | .inr 1 => .sink
  left_inv v := by cases v <;> rfl
  right_inv x := by rcases x with i | i <;> [rfl; fin_cases i <;> rfl]

-- There are finitely many vertices.
instance instFintypeVertex (k : ℕ) : Fintype (Vertex k) :=
  Fintype.ofEquiv _ (vertexEquiv k).symm

-- The edges: the players' feeders to the hub, their bypasses to the sink, and the trunk.
inductive Edge (k : ℕ)
  | feeder (i : Fin k)
  | bypass (i : Fin k)
  | trunk
  deriving DecidableEq

-- The edges as `Fin k ⊕ Fin k ⊕ Unit`.
def edgeEquiv (k : ℕ) : Edge k ≃ Fin k ⊕ Fin k ⊕ Unit where
  toFun e := match e with
    | .feeder i => .inl i
    | .bypass i => .inr (.inl i)
    | .trunk => .inr (.inr ())
  invFun x := match x with
    | .inl i => .feeder i
    | .inr (.inl i) => .bypass i
    | .inr (.inr _) => .trunk
  left_inv e := by cases e <;> rfl
  right_inv x := by rcases x with i | i | ⟨⟩ <;> rfl

-- There are finitely many edges.
instance instFintypeEdge (k : ℕ) : Fintype (Edge k) := Fintype.ofEquiv _ (edgeEquiv k).symm

-- The network of `k` players: the feeder of player `i` goes from its source to the hub and costs
-- `0`, its bypass goes from its source to the sink and costs `1 / (i + 1)`, and the trunk goes
-- from the hub to the sink and costs `1 + ε`. Every player connects its source to the sink. The
-- edges are bidirectional when `bidir` is `true`, and directed otherwise.
noncomputable def game (k : ℕ) (ε : ℝ≥0) (bidir : Bool) : Game (Fin k) (Vertex k) (Edge k) where
  tail e := match e with
    | .feeder i => .src i
    | .bypass i => .src i
    | .trunk => .hub
  head e := match e with
    | .feeder _ => .hub
    | .bypass _ => .sink
    | .trunk => .sink
  bidirectional _ := bidir
  edgeCost e := match e with
    | .feeder _ => 0
    | .bypass i => 1 / ((i : ℕ) + 1 : ℝ)
    | .trunk => 1 + ε
  edgeCost_nonneg e := by
    cases e <;> simp only
    · exact le_rfl
    · positivity
    · positivity
  source i := .src i
  sink _ := .sink

-- The players' costs, splitting the cost of each edge equally among its users.
noncomputable abbrev cost (k : ℕ) (ε : ℝ≥0) (bidir : Bool) :
    Fin k → (game k ε bidir).Profile → ℝ :=
  (game k ε bidir).toFairCostSharing.toCongestionGame.cost

-- There are finitely many routes.
noncomputable instance instFintypeStrategy (k : ℕ) (ε : ℝ≥0) (bidir : Bool) (i : Fin k) :
    Fintype ((game k ε bidir).Strategy i) :=
  Fintype.ofFinite _

-- Routes can be compared.
instance instDecidableEqStrategy (k : ℕ) (ε : ℝ≥0) (bidir : Bool) (i : Fin k) :
    DecidableEq ((game k ε bidir).Strategy i) :=
  fun p q => decidable_of_iff (p.val = q.val) Subtype.ext_iff.symm

variable {k : ℕ} {ε : ℝ≥0} {bidir : Bool}

-- The route along the player's bypass.
def bypassRoute (k : ℕ) (ε : ℝ≥0) (bidir : Bool) (i : Fin k) : (game k ε bidir).Strategy i :=
  ⟨[(.bypass i, .sink)], by simp [Game.IsWalk, Game.Allows, game], by simp [game]⟩

-- The route through the player's feeder, the hub and the trunk.
def trunkRoute (k : ℕ) (ε : ℝ≥0) (bidir : Bool) (i : Fin k) : (game k ε bidir).Strategy i :=
  ⟨[(.feeder i, .hub), (.trunk, .sink)], by simp [Game.IsWalk, Game.Allows, game],
    by simp [game]⟩

-- In the undirected network, the route of player `i` along its feeder to the hub, back along
-- the feeder of player `j ≠ i` to its source, and along the bypass of `j`.
def detourRoute (k : ℕ) (ε : ℝ≥0) {i j : Fin k} (hij : i ≠ j) : (game k ε true).Strategy i :=
  ⟨[(.feeder i, .hub), (.feeder j, .src j), (.bypass j, .sink)],
    by simp [Game.IsWalk, Game.Allows, game], by simp [game, hij]⟩

-- Every player takes its bypass.
def allBypass (k : ℕ) (ε : ℝ≥0) (bidir : Bool) : (game k ε bidir).Profile := bypassRoute k ε bidir

-- Every player takes the trunk.
def allTrunk (k : ℕ) (ε : ℝ≥0) (bidir : Bool) : (game k ε bidir).Profile := trunkRoute k ε bidir

-- In the undirected network, every player uses the bypass of player `j`: player `j` directly,
-- the others through the hub and the feeder of `j`.
def viaBypass (k : ℕ) (ε : ℝ≥0) (j : Fin k) : (game k ε true).Profile := fun i =>
  if h : i = j then bypassRoute k ε true i else detourRoute k ε h

end MathlibExt.GameTheory.FairConnection.HarmonicNetwork

end

namespace MathlibExt.GameTheory.FairConnection.HarmonicNetwork

open Finset PotentialGame NNReal

variable {k : ℕ} {ε : ℝ≥0} {bidir : Bool}

-- In the directed network an edge is traversed from its tail to its head.
private theorem allows_false {e : Edge k} {u v : Vertex k} :
    (game k ε false).Allows e u v ↔ u = (game k ε false).tail e ∧ v = (game k ε false).head e := by
  simp [Game.Allows, game]

-- No edge leaves the sink in the directed network.
private theorem isWalk_sink {l : List (Edge k × Vertex k)}
    (h : (game k ε false).IsWalk .sink l .sink) : l = [] := by
  rcases l with _ | ⟨⟨e, w⟩, l⟩
  · rfl
  · have := allows_false.mp h.1
    cases e <;> simp [game] at this

-- In the directed network a player has two routes: its bypass, and its feeder and the trunk.
private theorem eq_bypassRoute_or_eq_trunkRoute {i : Fin k} (p : (game k ε false).Strategy i) :
    p = bypassRoute k ε false i ∨ p = trunkRoute k ε false i := by
  obtain ⟨l, hw, -⟩ := p
  rcases l with _ | ⟨⟨e, w⟩, l⟩
  · simp [Game.IsWalk, game] at hw
  · obtain ⟨he, hl⟩ := hw
    rw [allows_false] at he
    cases e with
    | feeder j =>
      simp only [game, Vertex.src.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      rcases l with _ | ⟨⟨e', w'⟩, l⟩
      · simp [Game.IsWalk, game] at hl
      · obtain ⟨he', hl'⟩ := hl
        rw [allows_false] at he'
        cases e' with
        | feeder j' => simp [game] at he'
        | bypass j' => simp [game] at he'
        | trunk =>
          simp only [game] at he'
          obtain ⟨-, rfl⟩ := he'
          have := isWalk_sink hl'
          subst this
          right
          rfl
    | bypass j =>
      simp only [game, Vertex.src.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      have := isWalk_sink hl
      subst this
      left
      rfl
    | trunk => simp [game] at he

-- The two routes of a player differ.
private theorem bypassRoute_ne_trunkRoute (i : Fin k) :
    bypassRoute k ε bidir i ≠ trunkRoute k ε bidir i := by
  intro h
  have := congrArg Subtype.val h
  simp [bypassRoute, trunkRoute] at this

-- The edges of the bypass route.
private theorem routeEdges_bypassRoute (i : Fin k) :
    (game k ε bidir).routeEdges (bypassRoute k ε bidir i) = {.bypass i} := by
  simp [Game.routeEdges, bypassRoute]

-- The edges of the trunk route.
private theorem routeEdges_trunkRoute (i : Fin k) :
    (game k ε bidir).routeEdges (trunkRoute k ε bidir i) = {.feeder i, .trunk} := by
  simp [Game.routeEdges, trunkRoute]

-- The edges of a detour.
private theorem routeEdges_detourRoute {i j : Fin k} (hij : i ≠ j) :
    (game k ε true).routeEdges (detourRoute k ε hij) = {.feeder i, .feeder j, .bypass j} := by
  simp [Game.routeEdges, detourRoute]

-- A player's cost is the sum of its route's edge costs, each divided by its number of users.
private theorem cost_eq (s : (game k ε bidir).Profile) (i : Fin k) :
    cost k ε bidir i s = ∑ e ∈ (game k ε bidir).routeEdges (s i),
      (game k ε bidir).edgeCost e /
        (#{j | e ∈ (game k ε bidir).routeEdges (s j)} : ℕ) := rfl

-- The players using the trunk.
private def trunkUsers (s : (game k ε false).Profile) : Finset (Fin k) :=
  {j | s j = trunkRoute k ε false j}

-- On its bypass, player `i` pays `1 / (i + 1)`.
private theorem cost_of_bypass {s : (game k ε false).Profile} {i : Fin k}
    (hs : s i = bypassRoute k ε false i) : cost k ε false i s = 1 / ((i : ℕ) + 1 : ℝ) := by
  rw [cost_eq, hs, routeEdges_bypassRoute, sum_singleton]
  have hload : #{j | Edge.bypass i ∈ (game k ε false).routeEdges (s j)} = 1 := by
    rw [card_eq_one]
    refine ⟨i, ?_⟩
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · intro hj
      rcases eq_bypassRoute_or_eq_trunkRoute (s j) with h | h <;>
        rw [h] at hj <;> simp [routeEdges_bypassRoute, routeEdges_trunkRoute] at hj
      exact hj.symm
    · rintro rfl
      simp [hs, routeEdges_bypassRoute]
  rw [hload]
  simp [game]

-- On the trunk, player `i` pays `(1 + ε)` divided by the number of players on the trunk.
private theorem cost_of_trunk {s : (game k ε false).Profile} {i : Fin k}
    (hs : s i = trunkRoute k ε false i) :
    cost k ε false i s = (1 + ε) / (#(trunkUsers s) : ℝ) := by
  rw [cost_eq, hs, routeEdges_trunkRoute, sum_pair (by simp)]
  have hload : #{j | Edge.trunk ∈ (game k ε false).routeEdges (s j)} = #(trunkUsers s) := by
    congr 1
    ext j
    simp only [mem_filter, mem_univ, true_and, trunkUsers]
    rcases eq_bypassRoute_or_eq_trunkRoute (s j) with h | h
    · rw [h, routeEdges_bypassRoute]
      simp [bypassRoute_ne_trunkRoute]
    · rw [h, routeEdges_trunkRoute]
      simp
  rw [hload]
  simp [game]

-- The players on the trunk after player `i` switches to the trunk from all bypasses.
private theorem trunkUsers_update_allBypass (i : Fin k) :
    trunkUsers (Function.update (allBypass k ε false) i (trunkRoute k ε false i)) = {i} := by
  ext j
  simp only [trunkUsers, mem_filter, mem_univ, true_and, mem_singleton]
  constructor
  · intro h
    by_contra hji
    rw [Function.update_of_ne hji] at h
    exact bypassRoute_ne_trunkRoute j h
  · rintro rfl
    simp

-- All players on their bypasses is a pure Nash equilibrium.
private theorem isPureNash_allBypass : IsPureNash (cost k ε false) (allBypass k ε false) := by
  intro i a
  rw [cost_of_bypass (s := allBypass k ε false) rfl]
  rcases eq_bypassRoute_or_eq_trunkRoute a with rfl | rfl
  · rw [cost_of_bypass (by simp)]
  · rw [cost_of_trunk (by simp), trunkUsers_update_allBypass, card_singleton, Nat.cast_one,
      div_one]
    have h1 : 1 / ((i : ℕ) + 1 : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg (i : ℕ) : (0 : ℝ) ≤ (i : ℕ))]
    have h2 : (0 : ℝ) ≤ ε := ε.2
    linarith

-- With `ε > 0`, every pure Nash equilibrium has all players on their bypasses.
private theorem eq_allBypass_of_isPureNash (hε : 0 < ε) {s : (game k ε false).Profile}
    (hs : IsPureNash (cost k ε false) s) : s = allBypass k ε false := by
  by_contra hne
  have hT : (trunkUsers s).Nonempty := by
    by_contra h
    apply hne
    funext j
    rcases eq_bypassRoute_or_eq_trunkRoute (s j) with h' | h'
    · exact h'
    · exact absurd ⟨j, by simp [trunkUsers, h']⟩ h
  obtain ⟨m, hmT, hmax⟩ : ∃ m ∈ trunkUsers s, ∀ j ∈ trunkUsers s, j ≤ m :=
    ⟨_, max'_mem _ hT, fun j hj => le_max' _ j hj⟩
  have hm : s m = trunkRoute k ε false m := by simpa [trunkUsers] using hmT
  -- At most `m + 1` players use the trunk, as all of them have index at most `m`.
  have hcard : #(trunkUsers s) ≤ (m : ℕ) + 1 := by
    have hsub : (trunkUsers s).map Fin.valEmbedding ⊆ range ((m : ℕ) + 1) := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := mem_map.mp hx
      exact mem_range.mpr (Nat.lt_succ_of_le (hmax j hj))
    simpa using card_le_card hsub
  have hpos : 0 < #(trunkUsers s) := card_pos.mpr hT
  have h1 := hs m (bypassRoute k ε false m)
  rw [cost_of_trunk hm, cost_of_bypass (by simp)] at h1
  have hc : (#(trunkUsers s) : ℝ) ≤ (m : ℕ) + 1 := by exact_mod_cast hcard
  have hc0 : (0 : ℝ) < #(trunkUsers s) := by exact_mod_cast hpos
  have hε' : (0 : ℝ) < ε := hε
  rw [div_le_div_iff₀ hc0 (by positivity)] at h1
  nlinarith

-- All players on the trunk.
private theorem trunkUsers_allTrunk : trunkUsers (allTrunk k ε false) = univ := by
  ext j
  simp [trunkUsers, allTrunk]

-- At `ε = 0`, all players on the trunk is a pure Nash equilibrium.
private theorem isPureNash_allTrunk : IsPureNash (cost k 0 false) (allTrunk k 0 false) := by
  intro i a
  rw [cost_of_trunk (s := allTrunk k 0 false) rfl, trunkUsers_allTrunk, card_univ,
    Fintype.card_fin]
  rcases eq_bypassRoute_or_eq_trunkRoute a with rfl | rfl
  · rw [cost_of_bypass (by simp)]
    have hi : ((i : ℕ) + 1 : ℝ) ≤ k := by exact_mod_cast i.isLt
    simp only [NNReal.coe_zero, add_zero]
    exact one_div_le_one_div_of_le (by positivity) hi
  · have : Function.update (allTrunk k 0 false) i (trunkRoute k 0 false i) = allTrunk k 0 false :=
      Function.update_eq_self i (allTrunk k 0 false)
    rw [this, cost_of_trunk (s := allTrunk k 0 false) rfl, trunkUsers_allTrunk, card_univ,
      Fintype.card_fin]

-- The costs of the players are nonnegative.
private theorem cost_nonneg (s : (game k ε bidir).Profile) (i : Fin k) :
    0 ≤ cost k ε bidir i s := by
  rw [cost_eq]
  exact sum_nonneg fun e _ => div_nonneg ((game k ε bidir).edgeCost_nonneg e) (Nat.cast_nonneg _)

-- The social cost is nonnegative.
private theorem socialCost_nonneg (s : (game k ε bidir).Profile) :
    0 ≤ NoRegretDynamics.socialCost (cost k ε bidir) s :=
  sum_nonneg fun i _ => cost_nonneg s i

-- All players on their bypasses: the social cost is `H_k`.
private theorem socialCost_allBypass :
    NoRegretDynamics.socialCost (cost k ε false) (allBypass k ε false) = harmonic k := by
  rw [NoRegretDynamics.socialCost]
  rw [Finset.sum_congr rfl fun i _ => cost_of_bypass (s := allBypass k ε false) (i := i) rfl]
  rw [Fin.sum_univ_eq_sum_range (fun i => 1 / ((i : ℝ) + 1)) k]
  simp [harmonic]

-- All players on the trunk: the social cost is `1 + ε`.
private theorem socialCost_allTrunk (hk : 1 ≤ k) :
    NoRegretDynamics.socialCost (cost k ε false) (allTrunk k ε false) = 1 + ε := by
  rw [NoRegretDynamics.socialCost]
  rw [Finset.sum_congr rfl fun i _ => cost_of_trunk (s := allTrunk k ε false) (i := i) rfl]
  rw [trunkUsers_allTrunk, card_univ, Fintype.card_fin, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have : (k : ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hk)
  field_simp

-- A walk between distinct vertices ends with an edge into its last vertex.
private theorem exists_allows_of_isWalk {I V E : Type*} (G : Game I V E) {v : V} :
    ∀ (l : List (E × V)) {u : V}, G.IsWalk u l v → u ≠ v → ∃ q ∈ l, ∃ w, G.Allows q.1 w v
  | [], _, h, hne => absurd h hne
  | (e, w) :: l, u, h, _ => by
    obtain ⟨he, hl⟩ := h
    by_cases hw : w = v
    · subst hw
      exact ⟨(e, w), List.mem_cons_self .., u, he⟩
    · obtain ⟨q, hq, w', hq'⟩ := exists_allows_of_isWalk G l hl hw
      exact ⟨q, List.mem_cons_of_mem _ hq, w', hq'⟩

-- Every route uses an edge of cost at least `1 / k`: the bypass or trunk that enters the sink.
private theorem exists_mem_routeEdges {i : Fin k} (p : (game k ε bidir).Strategy i) :
    ∃ e ∈ (game k ε bidir).routeEdges p, 1 / (k : ℝ) ≤ (game k ε bidir).edgeCost e := by
  obtain ⟨⟨e, w⟩, hq, u, he⟩ :=
    exists_allows_of_isWalk (game k ε bidir) p.val p.property.1 (by simp [game])
  refine ⟨e, by simpa [Game.routeEdges] using ⟨w, hq⟩, ?_⟩
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Fin.pos i).ne'
  cases e with
  | feeder j => simp [Game.Allows, game] at he
  | bypass j =>
    have hj : ((j : ℕ) + 1 : ℝ) ≤ k := by exact_mod_cast j.isLt
    exact one_div_le_one_div_of_le (by positivity) hj
  | trunk =>
    have h1 : 1 / (k : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hk
    have h2 : (0 : ℝ) ≤ ε := ε.2
    simp only [game]
    linarith

-- Every player pays at least `1 / k²` at every profile.
private theorem one_div_div_le_cost (s : (game k ε bidir).Profile) (i : Fin k) :
    1 / (k : ℝ) / k ≤ cost k ε bidir i s := by
  obtain ⟨e, he, hce⟩ := exists_mem_routeEdges (s i)
  rw [cost_eq]
  refine le_trans ?_ (single_le_sum (f := fun e => (game k ε bidir).edgeCost e /
    (#{j | e ∈ (game k ε bidir).routeEdges (s j)} : ℕ))
    (fun e _ => div_nonneg ((game k ε bidir).edgeCost_nonneg e) (Nat.cast_nonneg _)) he)
  have hload : #{j | e ∈ (game k ε bidir).routeEdges (s j)} ≤ k := by
    simpa using card_filter_le (univ : Finset (Fin k)) _
  have hpos : 0 < #{j | e ∈ (game k ε bidir).routeEdges (s j)} :=
    card_pos.mpr ⟨i, by simpa using he⟩
  exact div_le_div₀ ((game k ε bidir).edgeCost_nonneg e) hce (by exact_mod_cast hpos)
    (by exact_mod_cast hload)

-- The routes of `viaBypass j`.
private theorem routeEdges_viaBypass (j i : Fin k) :
    (game k ε true).routeEdges (viaBypass k ε j i) =
      if i = j then {.bypass j} else {.feeder i, .feeder j, .bypass j} := by
  unfold viaBypass
  split_ifs with h
  · subst h
    exact routeEdges_bypassRoute i
  · exact routeEdges_detourRoute h

-- At `viaBypass j`, every player pays `1 / (j + 1)` divided by the number of players.
private theorem cost_viaBypass (j i : Fin k) :
    cost k ε true i (viaBypass k ε j) = 1 / ((j : ℕ) + 1 : ℝ) / k := by
  have hmem : ∀ i', Edge.bypass j ∈ (game k ε true).routeEdges (viaBypass k ε j i') := by
    intro i'
    rw [routeEdges_viaBypass]
    split_ifs <;> simp
  have hload : #{i' | Edge.bypass j ∈ (game k ε true).routeEdges (viaBypass k ε j i')} = k := by
    rw [filter_true_of_mem fun i' _ => hmem i', card_univ, Fintype.card_fin]
  rw [cost_eq, sum_eq_single (Edge.bypass j), hload]
  · simp [game]
  · intro e he hne
    rw [routeEdges_viaBypass] at he
    have hf : ∃ i', e = Edge.feeder i' := by
      split_ifs at he
      · exact absurd (mem_singleton.mp he) hne
      · simp only [mem_insert, mem_singleton] at he
        rcases he with rfl | rfl | rfl
        · exact ⟨i, rfl⟩
        · exact ⟨j, rfl⟩
        · exact absurd rfl hne
    obtain ⟨i', rfl⟩ := hf
    simp [game]
  · exact fun h => absurd (hmem i) h

-- The last player, whose bypass is the cheapest.
private def last (hk : 1 ≤ k) : Fin k := ⟨k - 1, by omega⟩

-- The bypass of the last player costs `1 / k`.
private theorem cast_last_add_one (hk : 1 ≤ k) : (((last hk : Fin k) : ℕ) + 1 : ℝ) = k := by
  simp only [last]
  rw [Nat.cast_sub hk]
  push_cast
  ring

-- At `viaBypass` with the cheapest bypass, every player pays `1 / k²`.
private theorem cost_viaBypass_last (hk : 1 ≤ k) (i : Fin k) :
    cost k ε true i (viaBypass k ε (last hk)) = 1 / (k : ℝ) / k := by
  rw [cost_viaBypass, cast_last_add_one hk]

-- Every profile of the undirected network costs at least `1 / k`.
private theorem one_div_le_socialCost (hk : 1 ≤ k) (t : (game k ε true).Profile) :
    1 / (k : ℝ) ≤ NoRegretDynamics.socialCost (cost k ε true) t := by
  rw [cost, PotentialGame.FairCostSharing.socialCost_eq_networkCost,
    PotentialGame.FairCostSharing.networkCost]
  obtain ⟨e, he, hce⟩ := exists_mem_routeEdges (t ⟨0, by omega⟩)
  refine hce.trans (single_le_sum (f := fun e => (game k ε true).toFairCostSharing.edgeCost e)
    (fun e _ => (game k ε true).edgeCost_nonneg e) ?_)
  simp only [mem_filter, mem_univ, true_and]
  exact card_pos.mpr ⟨⟨0, by omega⟩, mem_filter.mpr ⟨mem_univ _, he⟩⟩

-- `viaBypass` with the cheapest bypass costs `1 / k`.
private theorem socialCost_viaBypass_last (hk : 1 ≤ k) :
    NoRegretDynamics.socialCost (cost k ε true) (viaBypass k ε (last hk)) = 1 / (k : ℝ) := by
  rw [NoRegretDynamics.socialCost, sum_congr rfl fun i _ => cost_viaBypass_last hk i, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul]
  have : (k : ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hk)
  field_simp

-- The optimum of the undirected network is `1 / k`.
private theorem optCost_true (hk : 1 ≤ k) :
    PriceOfAnarchy.optCost (cost k ε true) = 1 / (k : ℝ) := by
  apply le_antisymm
  · exact (PriceOfAnarchy.optCost_le_socialCost _ _).trans (socialCost_viaBypass_last hk).le
  · have : Nonempty (game k ε true).Profile := ⟨viaBypass k ε (last hk)⟩
    exact le_ciInf fun t => one_div_le_socialCost hk t

end MathlibExt.GameTheory.FairConnection.HarmonicNetwork

public section

namespace MathlibExt.GameTheory.FairConnection.HarmonicNetwork

open Finset PotentialGame NNReal NoRegretDynamics PriceOfAnarchy

/-- **The $H_k$ price of stability is tight on directed single-sink networks.** Let $k \ge 1$
players share a sink $t$ in the fair connection game `game k ε bidir`, on the $k + 2$ vertices
$s_1, \dots, s_k$, a hub $v$ and $t$, whose edges are, for each player $i$, a feeder from $s_i$ to
$v$ of cost $0$ and a bypass from $s_i$ to $t$ of cost $1/i$, and the trunk from $v$ to $t$ of cost
$1 + \varepsilon$, for $\varepsilon \ge 0$. Each player $i$ chooses a simple route from $s_i$ to
$t$, and the cost of each edge is split equally among the players whose routes use it. The
network is directed when `bidir` is `false` and undirected when it is `true`. In Lean the players
are `i : Fin k`, and `i` is the player $i + 1$ of this description.
1. The network has $k + 2$ vertices.
2. For every $r < H_k$, where $H_k = \sum_{i=1}^{k} 1/i$, there is $\varepsilon > 0$ such that
   in the directed network the profile `allBypass`, in which every player takes its bypass, is
   the unique pure Nash equilibrium, and its social cost is more than $r$ times the optimal
   social cost.
3. At $\varepsilon = 0$, in the directed network both `allBypass`, of social cost $H_k$, and
   `allTrunk`, in which every player takes its feeder and the trunk, of social cost $1$, are pure
   Nash equilibria.
4. For every $\varepsilon \ge 0$, in the undirected network the profile in which every player
   routes through the cheapest bypass, of player $k$ (player $k$ directly, and every other player
   along its feeder to $v$ and back along the feeder of player $k$), is a pure Nash equilibrium of
   optimal social cost, and the pure Nash price of stability is $1$.

Source's version: Roughgarden and Tardos give the directed network for arbitrarily small
$\varepsilon > 0$ and show that its unique Nash equilibrium is all bypasses, of cost $H_k$, while
the optimum is $1 + \varepsilon$; they ask for the price of stability of the undirected network,
and Tardos and Wexler note that it falls to $1$ when the edges are undirected. The case
$\varepsilon = 0$ and the socially optimal equilibrium of the undirected network are derived here.

Source: T. Roughgarden and É. Tardos, *Introduction to the Inefficiency of Equilibria*, and
É. Tardos and T. Wexler, *Network Formation Games and the Potential Function Method*, in
N. Nisan, T. Roughgarden, É. Tardos and V. V. Vazirani (eds.), *Algorithmic Game Theory*,
Cambridge University Press, 2007, Chapters 17 and 19, read as posted by É. Tardos at Cornell
University: Example 17.3 and Figure 17.3 (pp. 447–448), Exercise 17.2 (p. 457), §19.3.1 with
Figure 19.3(b) (pp. 492–494), and Open Problems (p. 508).

Source: E. Anshelevich, A. Dasgupta, J. Kleinberg, É. Tardos, T. Wexler and T. Roughgarden,
*The Price of Stability for Network Design with Fair Cost Allocation*, SIAM Journal on Computing
38(4) (2008), 1602–1623 (not read). -/
theorem harmonic_priceOfStability_tight (k : ℕ) (hk : 1 ≤ k) :
    Fintype.card (Vertex k) = k + 2 ∧
    (∀ r : ℝ, r < harmonic k → ∃ ε : ℝ≥0, 0 < ε ∧
      (∀ s, IsPureNash (cost k ε false) s ↔ s = allBypass k ε false) ∧
      r * optCost (cost k ε false) < socialCost (cost k ε false) (allBypass k ε false)) ∧
    (IsPureNash (cost k 0 false) (allBypass k 0 false) ∧
      socialCost (cost k 0 false) (allBypass k 0 false) = harmonic k ∧
      IsPureNash (cost k 0 false) (allTrunk k 0 false) ∧
      socialCost (cost k 0 false) (allTrunk k 0 false) = 1) ∧
    ∀ ε : ℝ≥0,
      IsPureNash (cost k ε true) (viaBypass k ε ⟨k - 1, by omega⟩) ∧
      socialCost (cost k ε true) (viaBypass k ε ⟨k - 1, by omega⟩) =
        optCost (cost k ε true) ∧
      IsPriceOfStability (cost k ε true) (pureNashEquilibria (cost k ε true)) 1 := by
  have hH : (0 : ℝ) < harmonic k := by
    have := socialCost_allBypass (k := k) (ε := 0)
    rw [← this, socialCost]
    exact sum_pos (fun i _ => by rw [cost_of_bypass (s := allBypass k 0 false) rfl]; positivity)
      (univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
  refine ⟨?_, ?_, ⟨isPureNash_allBypass, socialCost_allBypass, isPureNash_allTrunk, ?_⟩, ?_⟩
  · rw [Fintype.card_congr (vertexEquiv k), Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  · intro r hr
    set H : ℝ := (harmonic k : ℝ)
    set δ := (H - r) / (2 * (|r| + 1)) with hδ
    have hδpos : 0 < δ := by
      rw [hδ]
      apply div_pos (by linarith)
      positivity
    set ε : ℝ≥0 := ⟨δ, hδpos.le⟩ with hε
    have hεδ : (ε : ℝ) = δ := rfl
    have hεpos : 0 < ε := hδpos
    refine ⟨ε, hεpos, fun s => ⟨eq_allBypass_of_isPureNash hεpos, ?_⟩, ?_⟩
    · rintro rfl
      exact isPureNash_allBypass
    · rw [socialCost_allBypass]
      have hO0 : 0 ≤ optCost (cost k ε false) := by
        have : Nonempty (game k ε false).Profile := ⟨allBypass k _ false⟩
        exact le_ciInf fun t => socialCost_nonneg t
      have hO1 : optCost (cost k ε false) ≤ 1 + δ := by
        rw [← hεδ]
        exact (optCost_le_socialCost _ _).trans (socialCost_allTrunk hk).le
      have hrδ : r * δ ≤ |r| * δ := mul_le_mul_of_nonneg_right (le_abs_self r) hδpos.le
      have hδ2 : (|r| + 1) * δ = (H - r) / 2 := by
        rw [hδ]
        field_simp
      have habs : 0 ≤ |r| := abs_nonneg r
      rcases le_or_gt r 0 with h | h
      · nlinarith
      · nlinarith
  · rw [socialCost_allTrunk hk]
    simp
  · intro ε
    have hlast : (⟨k - 1, by omega⟩ : Fin k) = last hk := rfl
    rw [hlast]
    refine ⟨fun i a => ?_, ?_, ?_⟩
    · rw [cost_viaBypass_last hk]
      exact one_div_div_le_cost _ i
    · rw [socialCost_viaBypass_last hk, optCost_true hk]
    · refine ⟨?_, by rw [optCost_true hk]; positivity, ?_⟩
      · rintro μ ⟨s, -, rfl⟩
        refine ⟨fun t => ?_, ?_⟩
        · dsimp only
          split_ifs <;> norm_num
        · simp
      · rw [image_pureNashEquilibria, one_mul]
        refine IsLeast.isGLB ⟨⟨viaBypass k ε (last hk), fun i a => ?_, ?_⟩, ?_⟩
        · rw [cost_viaBypass_last hk]
          exact one_div_div_le_cost _ i
        · rw [socialCost_viaBypass_last hk, optCost_true hk]
        · rintro x ⟨s, -, rfl⟩
          exact optCost_le_socialCost _ s

end MathlibExt.GameTheory.FairConnection.HarmonicNetwork

end
