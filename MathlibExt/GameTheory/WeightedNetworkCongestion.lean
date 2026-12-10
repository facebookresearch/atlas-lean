/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.WeightedAtomicCongestionGame
public import MathlibExt.Combinatorics.Graph.ArcNetworkWalk
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Fin

/-!
# Weighted network congestion games without pure Nash equilibria

Unlike congestion games with unit weights, which have pure Nash equilibria by Rosenthal's theorem,
weighted congestion games need not have one: there is a two-player single-commodity weighted network
congestion game, with polynomial delays of degree at most `2` and nonnegative coefficients, without
a pure Nash equilibrium (`exists_not_isPureNash`).

## Main results

* `exists_not_isPureNash`: weighted network congestion games may lack pure Nash equilibria.

## Implementation notes

The game is built from main's model of weighted congestion games
(`CongestionGame.weightedCost`): the strategies of both players are the simple paths from the
source to the sink of a network, each using the arcs on it. The weighted costs use only the
resources of each strategy and the latencies at weighted loads, so the `delay` field of the
underlying `CongestionGame`, a delay per number of users, is set to `0` and plays no part.

The instance is Goemans, Mirrokni and Vetta's. Its network has four vertices `1, 2, 3, 4` and six
arcs, `1 → 2`, `2 → 4`, `1 → 3`, `3 → 2`, `3 → 4` and `1 → 4`, with delays `x + 33`, `13 x`,
`3 x²`, `6 x²`, `x² + 44` and `47 x`. Two players, of weights `1` and `2`, route from vertex `1`
to vertex `4`. The network has no directed cycle, and a walk from a vertex to the sink is one of
an explicit list, by induction on the walk; so the paths from `1` to `4` are the four paths
`P₁ = (6)`, `P₂ = (3, 5)`, `P₃ = (3, 4, 2)` and `P₄ = (1, 2)`, numbering the arcs as listed. For
each of the sixteen profiles, an explicit deviation lowers some player's cost. On the profiles
`(P₁, P₂)`, `(P₃, P₂)`, `(P₃, P₄)` and `(P₁, P₄)` these deviations are the moves of the paper's
cycle of best responses.

## References

* M. Goemans, V. Mirrokni and A. Vetta, *Sink equilibria and convergence*, Proceedings of the
  46th Annual IEEE Symposium on Foundations of Computer Science (FOCS 2005), §4.1 and Figure 1.
* T. Harks and M. Klimm, *On the existence of pure Nash equilibria in weighted congestion games*,
  Mathematics of Operations Research 37(3) (2012); numbering of the preprint of 7 December 2010
  (the version read), <https://depositonce.tu-berlin.de/items/5b754124-1da2-49f5-a3b8-e81b40c6eec3>:
  Definition 2.1.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.GameTheory.WeightedNetworkCongestion

open Finset
open scoped NNReal
open MathlibExt.Combinatorics.Graph.ArcNetwork (IsArcWalk walk_cons_pair)
open MathlibExt.GameTheory.PotentialGame (CongestionGame IsPureNash)

/-! ### The instance of Goemans, Mirrokni and Vetta -/

-- Vertex `0` is the source and vertex `3` the sink; arc `k` is the paper's arc `k + 1`.
private def tl : Fin 6 → Fin 4
  | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 2 | 4 => 2 | 5 => 0

private def hd : Fin 6 → Fin 4
  | 0 => 1 | 1 => 3 | 2 => 2 | 3 => 1 | 4 => 3 | 5 => 3

-- The walks from each vertex to the sink.
private def walksFrom : Fin 4 → List (List (Fin 6))
  | 0 => [[0, 1], [2, 3, 1], [2, 4], [5]]
  | 1 => [[1]]
  | 2 => [[3, 1], [4]]
  | 3 => [[]]

private theorem mem_walksFrom :
    ∀ (l : List (Fin 6)) (u : Fin 4), IsArcWalk tl hd u 3 l → l ∈ walksFrom u
  | [], u, h => by
    obtain rfl : u = 3 := h.1 rfl
    simp [walksFrom]
  | a :: l, u, h => by
    obtain ⟨rfl, hw⟩ := walk_cons_pair h
    have ih := mem_walksFrom l (hd a) hw
    fin_cases a <;>
      simp only [Fin.isValue, Fin.reduceFinMk, tl, hd, walksFrom, List.mem_cons, List.not_mem_nil,
        or_false] at ih ⊢ <;>
      rcases ih with rfl | rfl <;> simp

-- The simple paths from the source to the sink.
private abbrev Path := {l : List (Fin 6) // IsArcWalk tl hd 0 3 l ∧ (0 :: l.map hd).Nodup}

-- The paper's paths `P₁ = (6)`, `P₂ = (3, 5)`, `P₃ = (3, 4, 2)` and `P₄ = (1, 2)`.
private def p1 : Path := ⟨[5], by simp [IsArcWalk, tl, hd], by decide⟩
private def p2 : Path := ⟨[2, 4], by simp [IsArcWalk, tl, hd], by decide⟩
private def p3 : Path := ⟨[2, 3, 1], by simp [IsArcWalk, tl, hd], by decide⟩
private def p4 : Path := ⟨[0, 1], by simp [IsArcWalk, tl, hd], by decide⟩

@[simp] private theorem p1_val : p1.val = [5] := rfl
@[simp] private theorem p2_val : p2.val = [2, 4] := rfl
@[simp] private theorem p3_val : p3.val = [2, 3, 1] := rfl
@[simp] private theorem p4_val : p4.val = [0, 1] := rfl

private theorem path_cases (p : Path) : p = p1 ∨ p = p2 ∨ p = p3 ∨ p = p4 := by
  have h := mem_walksFrom p.val 0 p.property.1
  simp only [walksFrom, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h
  · exact Or.inr (Or.inr (Or.inr (Subtype.ext h)))
  · exact Or.inr (Or.inr (Or.inl (Subtype.ext h)))
  · exact Or.inr (Or.inl (Subtype.ext h))
  · exact Or.inl (Subtype.ext h)

-- The game: each player's strategy uses the arcs of its path.
private def game : CongestionGame (Fin 2) (Fin 6) fun _ => Path where
  uses _ p := p.val.toFinset
  delay _ _ := 0

@[simp] private def wt : Fin 2 → ℝ≥0
  | 0 => 1 | 1 => 2

@[simp] private def qa : Fin 6 → ℝ
  | 2 => 3 | 3 => 6 | 4 => 1 | _ => 0

@[simp] private def qb : Fin 6 → ℝ
  | 0 => 1 | 1 => 13 | 5 => 47 | _ => 0

@[simp] private def qc : Fin 6 → ℝ
  | 0 => 33 | 4 => 44 | _ => 0

@[simp] private noncomputable def latency (e : Fin 6) (x : ℝ≥0) : ℝ :=
  qa e * (x : ℝ) ^ 2 + qb e * x + qc e

-- The cost of player `i` when the players use the paths `q 0` and `q 1`.
private theorem cost_eq (q : Fin 2 → Path) (i : Fin 2) :
    game.weightedCost wt latency i q =
      (wt i : ℝ) * ∑ e ∈ (q i).val.toFinset,
        latency e (∑ j, if e ∈ (q j).val.toFinset then wt j else 0) := by
  simp only [CongestionGame.weightedCost, CongestionGame.weightedLoad_eq_sum_ite]
  rfl

-- No profile is a pure Nash equilibrium: some player has a strictly better path. When player `1`
-- uses `P₃` or `P₄`, player `0` gains by moving to `P₁`, unless it is there already, in which case
-- player `1` gains by moving to `P₂`; when player `1` uses `P₁` or `P₂`, player `0` gains by
-- moving to `P₃`, unless it is there already, in which case player `1` gains by moving to `P₄`.
private theorem not_isPureNash (s : Fin 2 → Path) :
    ¬ IsPureNash (game.weightedCost wt latency) s := by
  intro h
  rcases path_cases (s 0) with h0 | h0 | h0 | h0 <;>
    rcases path_cases (s 1) with h1 | h1 | h1 | h1
  · -- (p1, p1): player 0 moves to p3.
    have hd := h 0 p3
    rw [cost_eq, cost_eq] at hd
    simp [Function.update_apply, Fin.sum_univ_two, h0, h1] at hd
    norm_num at hd
  · -- (p1, p2): player 0 moves to p3.
    have hd := h 0 p3
    rw [cost_eq, cost_eq] at hd
    simp [Function.update_apply, Fin.sum_univ_two, h0, h1] at hd
    norm_num at hd
  · -- (p1, p3): player 1 moves to p2.
    have hd := h 1 p2
    rw [cost_eq, cost_eq] at hd
    simp [Function.update_apply, Fin.sum_univ_two, h0, h1] at hd
    norm_num at hd
  · -- (p1, p4): player 1 moves to p2.
    have hd := h 1 p2
    rw [cost_eq, cost_eq] at hd
    simp [Function.update_apply, Fin.sum_univ_two, h0, h1] at hd
    norm_num at hd
  · -- (p2, p1): player 0 moves to p3.
    have hd := h 0 p3
    rw [cost_eq, cost_eq] at hd
    simp [Function.update_apply, Fin.sum_univ_two, h0, h1] at hd
    norm_num at hd
  · -- (p2, p2): player 0 moves to p3.
    have hd := h 0 p3
    rw [cost_eq, cost_eq] at hd
    simp [Function.update_apply, Fin.sum_univ_two, h0, h1] at hd
    norm_num at hd
  · -- (p2, p3): player 0 moves to p1.
    have hd := h 0 p1
    rw [cost_eq, cost_eq] at hd
    simp [Function.update_apply, Fin.sum_univ_two, h0, h1] at hd
    norm_num at hd
  · -- (p2, p4): player 0 moves to p1.
    have hd := h 0 p1
    rw [cost_eq, cost_eq] at hd
    simp [Function.update_apply, Fin.sum_univ_two, h0, h1] at hd
    norm_num at hd
  · -- (p3, p1): player 1 moves to p4.
    have hd := h 1 p4
    rw [cost_eq, cost_eq] at hd
    simp [Function.update_apply, Fin.sum_univ_two, h0, h1] at hd
    norm_num at hd
  · -- (p3, p2): player 1 moves to p4.
    have hd := h 1 p4
    rw [cost_eq, cost_eq] at hd
    simp [Function.update_apply, Fin.sum_univ_two, h0, h1] at hd
    norm_num at hd
  · -- (p3, p3): player 0 moves to p1.
    have hd := h 0 p1
    rw [cost_eq, cost_eq] at hd
    simp [Function.update_apply, Fin.sum_univ_two, h0, h1] at hd
    norm_num at hd
  · -- (p3, p4): player 0 moves to p1.
    have hd := h 0 p1
    rw [cost_eq, cost_eq] at hd
    simp [Function.update_apply, Fin.sum_univ_two, h0, h1] at hd
    norm_num at hd
  · -- (p4, p1): player 0 moves to p3.
    have hd := h 0 p3
    rw [cost_eq, cost_eq] at hd
    simp [Function.update_apply, Fin.sum_univ_two, h0, h1] at hd
    norm_num at hd
  · -- (p4, p2): player 0 moves to p3.
    have hd := h 0 p3
    rw [cost_eq, cost_eq] at hd
    simp [Function.update_apply, Fin.sum_univ_two, h0, h1] at hd
    norm_num at hd
  · -- (p4, p3): player 0 moves to p1.
    have hd := h 0 p1
    rw [cost_eq, cost_eq] at hd
    simp [Function.update_apply, Fin.sum_univ_two, h0, h1] at hd
    norm_num at hd
  · -- (p4, p4): player 0 moves to p1.
    have hd := h 0 p1
    rw [cost_eq, cost_eq] at hd
    simp [Function.update_apply, Fin.sum_univ_two, h0, h1] at hd
    norm_num at hd

/-! ### Weighted network congestion games may lack pure equilibria -/

/-- **Weighted congestion games with nonlinear delays may lack pure equilibria.** There is a
two-player single-commodity weighted network congestion game whose delay functions are polynomials
of degree at most $2$ with nonnegative coefficients and which has no pure Nash equilibrium.

Here the network is a finite directed multigraph, given by the tail and the head of each arc, with
a source and a sink, and it has at least one simple path from the source to the sink. Each player
$i$ has a weight $w_i > 0$ and chooses a simple path from the source to the sink. The load of an
arc is the total weight of the players whose paths use it, and player $i$ pays $w_i$ times the
sum, over the arcs of its path, of their delays at their loads (`CongestionGame.weightedCost`).
The delay of arc $e$ at load $x$ is $a_e x^2 + b_e x + c_e$ with $a_e, b_e, c_e \ge 0$.

Source: M. Goemans, V. Mirrokni and A. Vetta, *Sink equilibria and convergence*, Proceedings of
the 46th Annual IEEE Symposium on Foundations of Computer Science (FOCS 2005), §4.1 and Figure 1
(pp. 5–6 of the copy read, the published version posted on Goemans' page),
<https://math.mit.edu/~goemans/PAPERS/GoemansMirrokniVetta-2005-SinkEquilibriaAndConvergence.pdf>;
T. Harks and M. Klimm, *On the existence of pure Nash equilibria in weighted congestion games*,
Mathematics of Operations Research 37(3) (2012); numbering of the preprint of 7 December 2010 (the
version read), <https://depositonce.tu-berlin.de/items/5b754124-1da2-49f5-a3b8-e81b40c6eec3>:
Definition 2.1 (p. 5) and the account of Goemans, Mirrokni and Vetta's instance (p. 2). -/
theorem exists_not_isPureNash :
    ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (_ : DecidableEq E) (tail head : E → V)
      (src snk : V) (w : Fin 2 → ℝ≥0) (a b c : E → ℝ),
      (∀ i, 0 < w i) ∧ (∀ e, 0 ≤ a e ∧ 0 ≤ b e ∧ 0 ≤ c e) ∧
      Nonempty {l : List E // IsArcWalk tail head src snk l ∧ (src :: l.map head).Nodup} ∧
      ∀ s : Fin 2 → {l : List E // IsArcWalk tail head src snk l ∧ (src :: l.map head).Nodup},
        ¬ IsPureNash
          (CongestionGame.weightedCost
            (⟨fun _ p => p.val.toFinset, fun _ _ => 0⟩ : CongestionGame (Fin 2) E fun _ =>
              {l : List E // IsArcWalk tail head src snk l ∧ (src :: l.map head).Nodup})
            w fun e x => a e * (x : ℝ) ^ 2 + b e * x + c e) s := by
  refine ⟨Fin 4, Fin 6, inferInstance, inferInstance, inferInstance, tl, hd, 0, 3, wt, qa, qb, qc,
    fun i => ?_, fun e => ?_, ⟨p1⟩, not_isPureNash⟩
  · fin_cases i <;> simp
  · fin_cases e <;> norm_num

end MathlibExt.GameTheory.WeightedNetworkCongestion
