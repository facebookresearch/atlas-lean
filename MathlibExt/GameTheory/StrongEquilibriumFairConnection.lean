/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.CoalitionalEquilibrium
public import MathlibExt.GameTheory.FairConnectionGame
public import MathlibExt.GameTheory.FairCostSharingComputations
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Strong equilibria of fair connection games cost at most `H_k` times the optimum

In a fair connection game with `k` players, every strong equilibrium builds a network of cost at
most `H_k = 1 + 1/2 + ⋯ + 1/k` times the cost of the network of any profile. Strong equilibria
need not exist: a two-player fair connection game on a directed network with six edges has none.

## Main results

* `networkCost_le_harmonic_mul_of_isStrongEquilibrium`: the bound, for every fair connection game
  on a directed graph, and the game without a strong equilibrium.

The other declarations are helpers, each with a `--` comment: `coalitionPotential`,
`coalitionPotential_sub_erase`, `cost_le_coalitionPotential_sub_erase`,
`sum_cost_le_coalitionPotential` and `networkCost_le_harmonic_mul` for the bound, which holds for
every fair cost-sharing game; and, in `NoStrongEquilibrium`, the game `game` with its vertices
`Vertex` and edges `Edge`, the players' routes `route₀`, `route₀'`, `route₁` and `route₁'` with
their edges, `eq_route₀_or_eq_route₀'` and `eq_route₁_or_eq_route₁'` (each player has exactly two
routes), `congestion` and `cost_eq` for the costs, and `not_exists_isStrongEquilibrium`.

## Implementation notes

* **The bound.** For a set `Γ` of players and a profile `s'`, `coalitionPotential Γ s'` is the
  Rosenthal potential `∑ₑ cₑ H(nₑ)` of the players of `Γ` alone at `s'`, where `nₑ` counts the
  players of `Γ` using `e`. If the players of a nonempty `Γ` switch together from a strong
  equilibrium `s` to their strategies at `s'`, some `j ∈ Γ` does not gain. Its cost after the
  switch is at most its share `∑_{e ∈ s'_j} cₑ / nₑ`, as the players of `Γ` alone already put the
  load `nₑ` on its edges, and that share is the potential lost when `j` leaves `Γ`. Removing such
  players one at a time, by induction on `Γ`, the players' costs at `s` sum to at most the potential
  of all players at `s'`, which is at most `H_k` times the network cost at `s'`
  (`FairCostSharing.potential_le_harmonic_mul_networkCost`); and they sum to the network cost at
  `s` (`FairCostSharing.socialCost_eq_networkCost`). The argument never uses that the edges are
  directed: `networkCost_le_harmonic_mul` gives the bound for every fair cost-sharing game, and the
  theorem keeps the source's directed graphs as the unused hypothesis `_hdirected`.
* **No strong equilibrium.** In `NoStrongEquilibrium.game`, player `0` connects `s₁` to `t₁` by
  `e, c` or by `a, b, c`, and player `1` connects `s₂` to `t₂` by `b, f` or by `b, c, d`, on the
  directed edges `a : s₁ → s₂`, `e : s₁ → m`, `b : s₂ → m`, `c : m → t₁`, `f : m → t₂` and
  `d : t₁ → t₂` of costs `1, 2, 3, 3, 2, 1`. Each player has exactly these two routes. The profile
  of the first routes is a pure Nash equilibrium in which both pay `5`, but both pay `4` if they
  switch together to their second routes; in each of the three other profiles some player gains
  by switching alone.

## References

* Amir Epstein, Michal Feldman and Yishay Mansour, *Strong Equilibrium in Cost Sharing
  Connection Games*, Games and Economic Behavior 67 (2009), 51–68, Theorem 3.7 and its proof (the
  strong price of anarchy of a fair connection game with `n` players is at most `H(n)`), and
  Theorem 3.6 (1) with Fig. 1 (a) (a fair connection game without a strong equilibrium).
-/

@[expose] public section

namespace MathlibExt.GameTheory.FairConnection.StrongEquilibrium

open Finset PotentialGame

section Bound

variable {ι R : Type*} {S : ι → Type*} [Fintype ι] [Fintype R] [DecidableEq R]
  (G : FairCostSharing ι R S)

-- The Rosenthal potential `∑ₑ cₑ H(nₑ)` of the players of `Γ` alone at `s`, where `nₑ` counts
-- the players of `Γ` using `e`.
noncomputable def coalitionPotential (Γ : Finset ι) (s : ∀ i, S i) : ℝ :=
  ∑ e, G.edgeCost e * (harmonic #{i ∈ Γ | e ∈ G.uses i (s i)} : ℝ)

omit [Fintype ι] in
-- The potential lost when `j` leaves `Γ` is its share `∑_{e ∈ s_j} cₑ / nₑ`.
theorem coalitionPotential_sub_erase [DecidableEq ι] {Γ : Finset ι} {j : ι} (hj : j ∈ Γ)
    (s : ∀ i, S i) :
    coalitionPotential G Γ s - coalitionPotential G (Γ.erase j) s =
      ∑ e ∈ G.uses j (s j), G.edgeCost e / #{i ∈ Γ | e ∈ G.uses i (s i)} := by
  rw [coalitionPotential, coalitionPotential, ← sum_sub_distrib, ← sum_filter_add_sum_filter_not
    univ fun e => e ∈ G.uses j (s j), filter_mem_eq_inter, univ_inter]
  have hrest : ∑ e ∈ univ with e ∉ G.uses j (s j), (G.edgeCost e *
      (harmonic #{i ∈ Γ | e ∈ G.uses i (s i)} : ℝ) - G.edgeCost e *
        (harmonic #{i ∈ Γ.erase j | e ∈ G.uses i (s i)} : ℝ)) = 0 := by
    refine sum_eq_zero fun e he => ?_
    rw [mem_filter] at he
    rw [filter_erase, erase_eq_of_notMem (by simp [he.2]), sub_self]
  rw [hrest, add_zero]
  refine sum_congr rfl fun e he => ?_
  have hcard : #{i ∈ Γ | e ∈ G.uses i (s i)} = #{i ∈ Γ.erase j | e ∈ G.uses i (s i)} + 1 := by
    rw [filter_erase, card_erase_add_one (by simp [hj, he])]
  rw [hcard, harmonic_succ, Rat.cast_add, mul_add, add_sub_cancel_left]
  push_cast
  rw [div_eq_mul_inv]

-- If the players of `Γ` switch to their strategies at `s'`, the cost of `j ∈ Γ` is at most its
-- share of the potential of `Γ` at `s'`.
theorem cost_le_coalitionPotential_sub_erase [DecidableEq ι] {Γ : Finset ι} {j : ι}
    (hj : j ∈ Γ) (s s' : ∀ i, S i) :
    G.toCongestionGame.cost j (fun i => if i ∈ Γ then s' i else s i) ≤
      coalitionPotential G Γ s' - coalitionPotential G (Γ.erase j) s' := by
  rw [coalitionPotential_sub_erase G hj]
  change ∑ e ∈ G.uses j (if j ∈ Γ then s' j else s j),
    G.edgeCost e / G.toCongestionGame.load (fun i => if i ∈ Γ then s' i else s i) e ≤ _
  rw [ite_eq_left hj]
  refine sum_le_sum fun e he => ?_
  have hpos : 0 < #{i ∈ Γ | e ∈ G.uses i (s' i)} :=
    card_pos.2 ⟨j, mem_filter.2 ⟨hj, he⟩⟩
  have hle : #{i ∈ Γ | e ∈ G.uses i (s' i)} ≤
      G.toCongestionGame.load (fun i => if i ∈ Γ then s' i else s i) e := by
    refine card_le_card fun i hi => ?_
    rw [mem_filter] at hi
    change i ∈ univ.filter fun i => e ∈ G.uses i (if i ∈ Γ then s' i else s i)
    rw [mem_filter, ite_eq_left hi.1]
    exact ⟨mem_univ i, hi.2⟩
  exact div_le_div_of_nonneg_left (G.edgeCost_nonneg e) (by exact_mod_cast hpos)
    (by exact_mod_cast hle)

-- At a strong equilibrium `s`, the costs of the players of `Γ` sum to at most the potential of
-- `Γ` at any profile `s'`.
theorem sum_cost_le_coalitionPotential {s : ∀ i, S i}
    (hs : IsStrongEquilibrium G.toCongestionGame.cost s) (s' : ∀ i, S i) (Γ : Finset ι) :
    ∑ i ∈ Γ, G.toCongestionGame.cost i s ≤ coalitionPotential G Γ s' := by
  classical
  induction Γ using Finset.strongInduction with
  | H Γ ih =>
    rcases Γ.eq_empty_or_nonempty with rfl | hne
    · simp [coalitionPotential]
    · obtain ⟨j, hjΓ, hj⟩ := isStrongEquilibrium_iff_exists_cost_le.mp hs (Γ : Set ι)
        (by exact_mod_cast hne) (fun i => if i ∈ Γ then s' i else s i)
        fun i hi => ite_eq_right (by exact_mod_cast hi)
      have hjΓ' : j ∈ Γ := by exact_mod_cast hjΓ
      have h1 := cost_le_coalitionPotential_sub_erase G hjΓ' s s'
      have h2 := ih (Γ.erase j) (erase_ssubset hjΓ')
      rw [← add_sum_erase Γ _ hjΓ']
      linarith

-- At a strong equilibrium of a fair cost-sharing game with `k` players, the network costs at
-- most `H_k` times the network of any profile.
theorem networkCost_le_harmonic_mul {s : ∀ i, S i}
    (hs : IsStrongEquilibrium G.toCongestionGame.cost s) (s' : ∀ i, S i) :
    G.networkCost s ≤ harmonic (Fintype.card ι) * G.networkCost s' := by
  classical
  have hpot : coalitionPotential G univ s' = G.toCongestionGame.potential s' := by
    rw [FairCostSharing.potential_eq, coalitionPotential]
    rfl
  rw [← FairCostSharing.socialCost_eq_networkCost]
  calc NoRegretDynamics.socialCost G.toCongestionGame.cost s
      = ∑ i ∈ univ, G.toCongestionGame.cost i s := rfl
    _ ≤ coalitionPotential G univ s' := sum_cost_le_coalitionPotential G hs s' univ
    _ = G.toCongestionGame.potential s' := hpot
    _ ≤ harmonic (Fintype.card ι) * G.networkCost s' :=
      G.potential_le_harmonic_mul_networkCost s'

end Bound

namespace NoStrongEquilibrium

-- The vertices: the sources `s₁`, `s₂`, the middle vertex `m` and the sinks `t₁`, `t₂`.
inductive Vertex
  | s₁
  | s₂
  | m
  | t₁
  | t₂
  deriving DecidableEq

-- The six edges.
inductive Edge
  | a
  | b
  | c
  | d
  | e
  | f
  deriving DecidableEq

-- There are six edges.
instance instFintypeEdge : Fintype Edge :=
  ⟨{.a, .b, .c, .d, .e, .f}, fun x => by cases x <;> simp⟩

-- The game of Epstein, Feldman and Mansour's Fig. 1 (a): the directed edges `a : s₁ → s₂`,
-- `e : s₁ → m`, `b : s₂ → m`, `c : m → t₁`, `f : m → t₂` and `d : t₁ → t₂` of costs
-- `1, 2, 3, 3, 2, 1`; player `0` connects `s₁` to `t₁` and player `1` connects `s₂` to `t₂`.
noncomputable def game : Game (Fin 2) Vertex Edge where
  tail x := match x with
    | .a => .s₁
    | .b => .s₂
    | .c => .m
    | .d => .t₁
    | .e => .s₁
    | .f => .m
  head x := match x with
    | .a => .s₂
    | .b => .m
    | .c => .t₁
    | .d => .t₂
    | .e => .m
    | .f => .t₂
  bidirectional _ := false
  edgeCost x := match x with
    | .a => 1
    | .b => 3
    | .c => 3
    | .d => 1
    | .e => 2
    | .f => 2
  edgeCost_nonneg x := by cases x <;> norm_num
  source i := if i = 0 then .s₁ else .s₂
  sink i := if i = 0 then .t₁ else .t₂

private theorem allows_s₁ {x : Edge} {w : Vertex} :
    game.Allows x .s₁ w ↔ (x = .a ∧ w = .s₂) ∨ (x = .e ∧ w = .m) := by
  cases x <;> cases w <;> simp [Game.Allows, game]

private theorem allows_s₂ {x : Edge} {w : Vertex} : game.Allows x .s₂ w ↔ x = .b ∧ w = .m := by
  cases x <;> cases w <;> simp [Game.Allows, game]

private theorem allows_m {x : Edge} {w : Vertex} :
    game.Allows x .m w ↔ (x = .c ∧ w = .t₁) ∨ (x = .f ∧ w = .t₂) := by
  cases x <;> cases w <;> simp [Game.Allows, game]

private theorem allows_t₁ {x : Edge} {w : Vertex} : game.Allows x .t₁ w ↔ x = .d ∧ w = .t₂ := by
  cases x <;> cases w <;> simp [Game.Allows, game]

private theorem not_allows_t₂ (x : Edge) (w : Vertex) : ¬game.Allows x .t₂ w := by
  cases x <;> cases w <;> simp [Game.Allows, game]

private theorem source_zero : game.source 0 = .s₁ := rfl
private theorem source_one : game.source 1 = .s₂ := rfl
private theorem sink_zero : game.sink 0 = .t₁ := rfl
private theorem sink_one : game.sink 1 = .t₂ := rfl

-- Player `0`'s route `e, c`.
def route₀ : game.Strategy 0 :=
  ⟨[(.e, .m), (.c, .t₁)], by simp [Game.IsWalk, Game.Allows, game], by simp [game]⟩

-- Player `0`'s route `a, b, c`.
def route₀' : game.Strategy 0 :=
  ⟨[(.a, .s₂), (.b, .m), (.c, .t₁)], by simp [Game.IsWalk, Game.Allows, game], by simp [game]⟩

-- Player `1`'s route `b, f`.
def route₁ : game.Strategy 1 :=
  ⟨[(.b, .m), (.f, .t₂)], by simp [Game.IsWalk, Game.Allows, game], by simp [game]⟩

-- Player `1`'s route `b, c, d`.
def route₁' : game.Strategy 1 :=
  ⟨[(.b, .m), (.c, .t₁), (.d, .t₂)], by simp [Game.IsWalk, Game.Allows, game], by simp [game]⟩

private theorem isWalk_t₂ {l : List (Edge × Vertex)} {v : Vertex} (h : game.IsWalk .t₂ l v) :
    l = [] ∧ v = .t₂ := by
  rcases l with _ | ⟨⟨x, w⟩, l⟩
  · exact ⟨rfl, h.symm⟩
  · exact absurd h.1 (not_allows_t₂ x w)

private theorem isWalk_t₁_t₁ {l : List (Edge × Vertex)} (h : game.IsWalk .t₁ l .t₁) : l = [] := by
  rcases l with _ | ⟨⟨x, w⟩, l⟩
  · rfl
  · obtain ⟨rfl, rfl⟩ := allows_t₁.mp h.1
    exact absurd (isWalk_t₂ h.2).2 (by simp)

private theorem isWalk_m_t₁ {l : List (Edge × Vertex)} (h : game.IsWalk .m l .t₁) :
    l = [(.c, .t₁)] := by
  rcases l with _ | ⟨⟨x, w⟩, l⟩
  · simp [Game.IsWalk] at h
  · rcases allows_m.mp h.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [isWalk_t₁_t₁ h.2]
    · exact absurd (isWalk_t₂ h.2).2 (by simp)

private theorem isWalk_m_t₂ {l : List (Edge × Vertex)} (h : game.IsWalk .m l .t₂) :
    l = [(.c, .t₁), (.d, .t₂)] ∨ l = [(.f, .t₂)] := by
  rcases l with _ | ⟨⟨x, w⟩, l⟩
  · simp [Game.IsWalk] at h
  · rcases allows_m.mp h.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · left
      have h2 := h.2
      rcases l with _ | ⟨⟨y, u⟩, l⟩
      · simp [Game.IsWalk] at h2
      · obtain ⟨rfl, rfl⟩ := allows_t₁.mp h2.1
        rw [(isWalk_t₂ h2.2).1]
    · right
      rw [(isWalk_t₂ h.2).1]

-- Player `0` has exactly the routes `e, c` and `a, b, c`.
theorem eq_route₀_or_eq_route₀' (p : game.Strategy 0) : p = route₀ ∨ p = route₀' := by
  obtain ⟨l, hw, hn⟩ := p
  rw [source_zero, sink_zero] at hw
  rcases l with _ | ⟨⟨x, w⟩, l⟩
  · simp [Game.IsWalk] at hw
  · rcases allows_s₁.mp hw.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hl := hw.2
      rcases l with _ | ⟨⟨y, u⟩, l⟩
      · simp [Game.IsWalk] at hl
      · obtain ⟨rfl, rfl⟩ := allows_s₂.mp hl.1
        have hm : l = [(.c, .t₁)] := isWalk_m_t₁ hl.2
        subst hm
        exact Or.inr rfl
    · have hm : l = [(.c, .t₁)] := isWalk_m_t₁ hw.2
      subst hm
      exact Or.inl rfl

-- Player `1` has exactly the routes `b, f` and `b, c, d`.
theorem eq_route₁_or_eq_route₁' (p : game.Strategy 1) : p = route₁ ∨ p = route₁' := by
  obtain ⟨l, hw, hn⟩ := p
  rw [source_one, sink_one] at hw
  rcases l with _ | ⟨⟨x, w⟩, l⟩
  · simp [Game.IsWalk] at hw
  · obtain ⟨rfl, rfl⟩ := allows_s₂.mp hw.1
    rcases isWalk_m_t₂ hw.2 with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl rfl

-- The game as a congestion game, with the delay of an edge its cost divided by its load.
noncomputable abbrev congestion : CongestionGame (Fin 2) Edge game.Strategy :=
  game.toFairCostSharing.toCongestionGame

-- A player's cost, with the load of an edge counted over the two players.
theorem cost_eq (t : game.Profile) (i : Fin 2) :
    congestion.cost i t = ∑ x ∈ game.routeEdges (t i), game.edgeCost x /
      ((if x ∈ game.routeEdges (t 0) then 1 else 0) +
        (if x ∈ game.routeEdges (t 1) then 1 else 0) : ℕ) := by
  refine sum_congr rfl fun x _ => ?_
  change game.edgeCost x / ((#(univ.filter fun j => x ∈ game.routeEdges (t j)) : ℕ) : ℝ) = _
  rw [card_filter, Fin.sum_univ_two]

-- The edges of the route `e, c`.
theorem routeEdges_route₀ : game.routeEdges route₀ = {.e, .c} := by
  simp [Game.routeEdges, route₀]

-- The edges of the route `a, b, c`.
theorem routeEdges_route₀' : game.routeEdges route₀' = {.a, .b, .c} := by
  simp [Game.routeEdges, route₀']

-- The edges of the route `b, f`.
theorem routeEdges_route₁ : game.routeEdges route₁ = {.b, .f} := by
  simp [Game.routeEdges, route₁]

-- The edges of the route `b, c, d`.
theorem routeEdges_route₁' : game.routeEdges route₁' = {.b, .c, .d} := by
  simp [Game.routeEdges, route₁']

-- The game has no strong equilibrium.
theorem not_exists_isStrongEquilibrium : ¬∃ s, IsStrongEquilibrium congestion.cost s := by
  rintro ⟨s, hs⟩
  rcases eq_route₀_or_eq_route₀' (s 0) with h0 | h0 <;>
    rcases eq_route₁_or_eq_route₁' (s 1) with h1 | h1
  · -- both pay `5`, and both pay `4` if they switch together
    have t0 : Function.update (Function.update s 0 route₀') 1 route₁' 0 = route₀' := by simp
    have t1 : Function.update (Function.update s 0 route₀') 1 route₁' 1 = route₁' := by simp
    obtain ⟨i, -, hi⟩ := isStrongEquilibrium_iff_exists_cost_le.mp hs Set.univ Set.univ_nonempty
      (Function.update (Function.update s 0 route₀') 1 route₁')
      fun i hi => absurd (Set.mem_univ i) hi
    rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl
    · rw [cost_eq, cost_eq, t0, t1, h0, h1, routeEdges_route₀', routeEdges_route₁',
        routeEdges_route₀, routeEdges_route₁] at hi
      norm_num [game] at hi
    · rw [cost_eq, cost_eq, t0, t1, h0, h1, routeEdges_route₀', routeEdges_route₁',
        routeEdges_route₀, routeEdges_route₁] at hi
      norm_num [game] at hi
  · -- player `1` pays `11/2`, and `5` on `b, f`
    have h := hs.isPureNash 1 route₁
    rw [cost_eq, cost_eq, Function.update_self, Function.update_of_ne (by decide), h0, h1,
      routeEdges_route₀, routeEdges_route₁, routeEdges_route₁'] at h
    norm_num [game] at h
  · -- player `0` pays `11/2`, and `5` on `e, c`
    have h := hs.isPureNash 0 route₀
    rw [cost_eq, cost_eq, Function.update_self, Function.update_of_ne (by decide), h0, h1,
      routeEdges_route₀, routeEdges_route₀', routeEdges_route₁] at h
    norm_num [game] at h
  · -- player `0` pays `4`, and `7/2` on `e, c`
    have h := hs.isPureNash 0 route₀
    rw [cost_eq, cost_eq, Function.update_self, Function.update_of_ne (by decide), h0, h1,
      routeEdges_route₀, routeEdges_route₀', routeEdges_route₁'] at h
    norm_num [game] at h

end NoStrongEquilibrium

/-- **Strong equilibria of fair connection games cost at most $H_k$ times the optimum.** Let $G$
be a fair connection game with $k$ players on a directed graph with nonnegative edge costs, and let
$H_k = \sum_{j=1}^k 1/j$. Every strong equilibrium $s$ of $G$ satisfies
$C(s) \le H_k \cdot C(s^*)$ for every profile $s^*$, where $C$ denotes the total cost of the edges
in use. The bound holds without the assumption that the edges are directed, so the hypothesis
`_hdirected` is not used: `networkCost_le_harmonic_mul` proves it for every fair cost-sharing game.
Strong equilibria need not exist: consider the two-player fair connection
game on the directed edges $a : s_1 \to s_2$, $e : s_1 \to m$, $b : s_2 \to m$, $c : m \to t_1$,
$f : m \to t_2$ and $d : t_1 \to t_2$ of costs $1, 2, 3, 3, 2, 1$, in which one player connects
$s_1$ to $t_1$ and the other connects $s_2$ to $t_2$; it has no strong equilibrium.

Here a strong equilibrium is a profile from which no nonempty coalition of players has a joint
deviation lowering the cost of each of its members.

Source's version: Theorem 3.7 bounds the strong price of anarchy of a fair connection game with $n$
players, played on a directed graph, by $H(n)$; Theorem 3.6 (1) states that a multi-commodity fair
connection game on a series-parallel graph can have no strong equilibrium, and its proof uses the
game of Fig. 1 (a), the game above; the bound for networks with bidirectional edges is derived
here.

Source: Amir Epstein, Michal Feldman and Yishay Mansour, "Strong Equilibrium in Cost Sharing
Connection Games", *Games and Economic Behavior* 67 (2009), 51–68, Theorems 3.6 and 3.7 (read in
the published version as posted on M. Feldman's page at Tel Aviv University). -/
theorem networkCost_le_harmonic_mul_of_isStrongEquilibrium {I V E : Type*} [Fintype I] [Fintype E]
    [DecidableEq E] (G : Game I V E) :
    (∀ (_hdirected : ∀ x, G.bidirectional x = false) (s : G.Profile),
      IsStrongEquilibrium G.toFairCostSharing.toCongestionGame.cost s →
      ∀ s' : G.Profile, G.toFairCostSharing.networkCost s ≤
        harmonic (Fintype.card I) * G.toFairCostSharing.networkCost s') ∧
    (∀ x, NoStrongEquilibrium.game.bidirectional x = false) ∧
      ¬∃ s : NoStrongEquilibrium.game.Profile,
        IsStrongEquilibrium NoStrongEquilibrium.game.toFairCostSharing.toCongestionGame.cost s :=
  ⟨fun _ _ hs s' => networkCost_le_harmonic_mul G.toFairCostSharing hs s', fun _ => rfl,
    NoStrongEquilibrium.not_exists_isStrongEquilibrium⟩

end MathlibExt.GameTheory.FairConnection.StrongEquilibrium
