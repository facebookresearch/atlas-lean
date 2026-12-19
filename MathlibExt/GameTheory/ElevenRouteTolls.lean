/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.LemkeHowson
public import MathlibExt.Analysis.Convex.StdSimplexWeights
import Mathlib.Tactic

/-! # The eleven-route unit-toll network -/

@[expose] public section

open Finset Convexity MathlibExt.GameTheory.LemkeHowsonWanted

namespace MathlibExt.GameTheory.ElevenRouteTolls

/-- **Directed roads of the unit-toll network.**
The seven vertices are numbered $0$ (source), $1$ (top junction), $2$ (upper detour),
$3$ (middle left), $4$ (middle junction), $5$ (lower detour), $6$ (sink). The fourteen
road labels denote distinct roads even when they have identical endpoints. In order, they
are the direct road, the top feeder, three parallel exits, the two upper detour edges,
the direct middle entrance, the feeder to the two parallel middle entrances, those two
entrances, the straight exit, and the two lower detour edges. Every road has toll one.

Source: Karlin and Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
Exercise 3.1 and Figure 3.16, p. 70, specify the unit-toll graph. The labels are assigned here. -/
def ends : Fin 14 → Fin 7 × Fin 7 :=
  ![(0,6), (0,1), (1,6), (1,6), (1,6), (1,2), (2,6),
    (0,4), (0,3), (3,4), (3,4), (4,6), (4,5), (5,6)]

/-- **Directed walk from a given vertex to the sink.**
For the seven-vertex unit-toll network, a list of road labels is a route from $v$ when it
follows the directed endpoints starting at $v$ and ends at vertex six. The empty list is
allowed exactly at the sink. Road identities, not just vertex sequences, matter here.

Source: Karlin and Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
Example 3.1.3, p. 56, describes the players' routes; Exercise 3.1, Figure 3.16, p. 70, supplies
the network. The recursive walk predicate encodes that figure here. -/
def walk : Fin 7 → List (Fin 14) → Prop
  | v, [] => v = 6
  | v, e :: es => (ends e).1 = v ∧ walk (ends e).2 es

/-- **Route numbering for the eleven-route network.**
Route $0$ uses the direct road. Routes $1,2,3,4$ share the top feeder, then use one of three
direct exits or the two-edge detour, respectively. Routes $5$ through $10$ enumerate the
three middle entrances in order (straight, then either parallel entrance after their common
feeder), each followed by the straight or two-edge exit, in that order.

Source: Karlin and Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
Exercise 3.1, Figure 3.16, p. 70. The route numbering and exhaustive lists are obtained here
from the displayed directed roads. -/
def route : Fin 11 → List (Fin 14) :=
  ![[0], [1,2], [1,3], [1,4], [1,5,6], [7,11], [7,12,13],
    [8,9,11], [8,9,12,13], [8,10,11], [8,10,12,13]]

private def tails : Fin 7 → Finset (List (Fin 14)) :=
  ![univ.image route, {[2], [3], [4], [5,6]}, {[6]},
    {[9,11], [9,12,13], [10,11], [10,12,13]}, {[11], [12,13]}, {[13]}, {[]}]

private theorem tails_spec (v : Fin 7) (es : List (Fin 14)) : walk v es ↔ es ∈ tails v := by
  have unfoldAt : ∀ u : Fin 7, tails u = (if u = 6 then {[]} else ∅) ∪
      (univ.filter fun e => (ends e).1 = u).biUnion
        (fun e => (tails (ends e).2).image (List.cons e)) := by decide
  induction es generalizing v with
  | nil =>
    change v = 6 ↔ [] ∈ tails v; fin_cases v <;> decide
  | cons e es ih =>
    change ((ends e).1 = v ∧ walk (ends e).2 es) ↔ _
    refine (and_congr_right fun _ => ih (ends e).2).trans ?_
    conv_rhs => rw [unfoldAt v]
    by_cases hv : v = 6 <;> simp [hv, and_comm]

/-- **The eleven pure strategies are exactly the complete directed walks.**
A list of the fourteen road labels is a walk from source zero to sink six if and only if it
is the route of one of the eleven indices. The indexing is injective, so no walk is counted
twice, including walks distinguished only by parallel roads.

Source: Karlin and Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
Exercise 3.1, Figure 3.16, p. 70, gives the network. The exhaustive enumeration and its
uniqueness are proved here. -/
theorem complete_routes : Function.Injective route ∧
    ∀ es : List (Fin 14), walk 0 es ↔ ∃ i, route i = es := by
  refine ⟨by decide, fun es => ?_⟩
  rw [tails_spec]; change es ∈ univ.image route ↔ _; simp

/-- **Unit common-road toll.**
For route indices $i,j$ in the eleven-route network, the traveler pays the troll the number
of distinct road labels traversed by both. This is a symmetric real payoff, maximized by the
troll and minimized by the traveler; mixed payoffs use independent draws of complete routes.

Source: Karlin and Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
Example 3.1.3, p. 56, gives the shared-road payoff; Exercise 3.1, Figure 3.16, p. 70, sets
every toll to one. The finite-intersection representation is used here. -/
def toll (i j : Fin 11) : ℝ := ((route i).toFinset ∩ (route j).toFinset).card

private def table : Fin 11 → Fin 11 → ℕ :=
  ![![1,0,0,0,0,0,0,0,0,0,0], ![0,2,1,1,1,0,0,0,0,0,0], ![0,1,2,1,1,0,0,0,0,0,0],
    ![0,1,1,2,1,0,0,0,0,0,0], ![0,1,1,1,3,0,0,0,0,0,0], ![0,0,0,0,0,2,1,1,0,1,0],
    ![0,0,0,0,0,1,3,0,2,0,2], ![0,0,0,0,0,1,0,3,2,2,1], ![0,0,0,0,0,0,2,2,4,1,3],
    ![0,0,0,0,0,1,0,2,1,3,2], ![0,0,0,0,0,0,2,1,3,2,4]]

private theorem toll_table (i j : Fin 11) : toll i j = table i j := by
  have eq : ∀ a b, ((route a).toFinset ∩ (route b).toFinset).card = table a b := by decide
  exact congrArg Nat.cast (eq i j)

private theorem symm_toll (i j : Fin 11) : toll i j = toll j i := by simp [toll, inter_comm]

private abbrev Law := StdSimplex ℝ (Fin 11)
private noncomputable abbrev v : ℝ := 171/439
local notation "numer" => (![171,38,38,38,19,54,27,18,9,18,9] : Fin 11 → ℕ)

/-- **A fully supported strategy for the eleven-route game.**
Choose the routes with probabilities proportional to $(171,38,38,38,19,54,27,18,9,18,9)$;
the normalizing sum is $439$. The first five entries are the direct road, then the three short
upper routes and the upper detour. The final six are the middle entrance-exit pairs in
row-major order (straight entrance, then the two feeder variants; straight exit before detour).
These last masses use independent entrance and exit choices conditional on the middle branch.

Source: Karlin and Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
Exercise 3.1, Figure 3.16, p. 70, asks for the solution. Claim 3.1.5, pp. 57–58, gives the
series-parallel rule; the eleven probabilities for this figure are computed here. -/
noncomputable def strategy : StdSimplex ℝ (Fin 11) := StdSimplex.ofWeights
    (fun i => numer i / 439) (fun i => by positivity) (by
      rw [← sum_div, ← Nat.cast_sum]; norm_num [Fin.sum_univ_ofNat])

private theorem weight_pos (j : Fin 11) : 0 < strategy.weights j := by
  have pos : ∀ i, 0 < numer i := by decide
  simp only [strategy, StdSimplex.ofWeights_weights]; positivity [pos j]

private noncomputable def reply (p : Law) (j : Fin 11) := ∑ i, p.weights i * toll i j

private theorem certificate (p : Law) :
    bilinPayoff toll p strategy = ∑ i, strategy.weights i * reply p i := bilinPayoff_eq_right ..

private theorem avg (q : Law) (C : ℝ) : ∑ j, q.weights j * C = C := by
  rw [← sum_mul, q.total_of_fintype, one_mul]

private theorem flip (p q : Law) : bilinPayoff toll p q = bilinPayoff toll q p := by
  rw [bilinPayoff_eq_left, bilinPayoff_eq_right toll q p]; congr 1; ext i
  congr 1; apply sum_congr rfl; intro j _; rw [symm_toll, mul_comm]

private theorem equalize (q : Law) (h : ∀ i, reply q i = v) (p : Law) :
    bilinPayoff toll q p = v := by
  rw [bilinPayoff_eq_right]
  change (∑ j, p.weights j * reply q j) = v
  simp only [h, avg]

private theorem strategy_reply (j : Fin 11) : reply strategy j = v := by
  fin_cases j <;> norm_num [reply, strategy, toll_table, table, Fin.sum_univ_ofNat, v]

/-- **Effective resistance and game value of the unit-toll network.**
For the fourteen unit roads, combine resistances in series by addition and in parallel by
$p(a,b)=ab/(a+b)$. The direct branch has resistance $1$, the upper branch $9/7$ and the
middle branch $19/15$. In parallel they give $171/439$. Either player using the explicit
fully supported route law equalizes the expected common-road toll at this value against
every opponent distribution on the eleven complete routes.

Source: Karlin and Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
Exercise 3.1, Figure 3.16, p. 70, asks for the unit-toll game. Claim 3.1.5, pp. 57–58,
identifies the value with the effective resistance. The branch reductions, numerical value
and equalization certificate for this specific figure are worked out here. -/
theorem unit_network_value :
    let p := fun a b : ℝ => a*b/(a+b)
    let upper := 1 + p (p 1 1) (p 1 (1+1))
    let middle := p 1 (1 + p 1 1) + p 1 (1+1)
    upper = 9/7 ∧ middle = 19/15 ∧ p 1 (p upper middle) = 171/439 ∧
      ∀ q : StdSimplex ℝ (Fin 11), bilinPayoff toll strategy q = 171/439 ∧
        bilinPayoff toll q strategy = 171/439 := by
  refine ⟨by norm_num, by norm_num, by norm_num, fun q => ?_⟩
  exact ⟨equalize strategy strategy_reply q, (flip ..).trans (equalize strategy strategy_reply q)⟩

/-- **All optimal route distributions for both players.**
Let $q$ be a probability distribution on complete routes in the fourteen-road unit-toll game.
It guarantees at least $171/439$ as troll exactly when it guarantees at most $171/439$ as
traveler. In either role the criterion is the following, in units of $1/439$. The direct
mass is $171$; the three single upper exits carry $38$ each and the upper detour carries $19$.
In the middle $3\times2$ table, the straight entrance and two entrances sharing a feeder have
row totals $(81,27,27)$; the straight exit and the detour have column totals $(90,45)$.
Any coupling with those margins works; entrance and exit need not be independent.

Source: Karlin and Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
Exercise 3.1, Figure 3.16, p. 70, asks to solve this network. Claim 3.1.5, pp. 57–58, gives
a recursive optimal strategy, not a description of all optimal joint laws. The necessity
and sufficiency of these specific route margins are established here. -/
theorem all_optimal_iff (q : StdSimplex ℝ (Fin 11)) :
    let w := q.weights
    let margins := w 0 = 171/439 ∧ w 1 = 38/439 ∧ w 2 = 38/439 ∧ w 3 = 38/439 ∧
      w 4 = 19/439 ∧ w 5 + w 6 = 81/439 ∧ w 7 + w 8 = 27/439 ∧ w 9 + w 10 = 27/439 ∧
      w 5 + w 7 + w 9 = 90/439 ∧ w 6 + w 8 + w 10 = 45/439
    ((∀ p, 171/439 ≤ bilinPayoff toll q p) ↔ margins) ∧
      ((∀ p, bilinPayoff toll p q ≤ 171/439) ↔ margins) := by
  intro w margins
  have iffEq : (∀ i, reply q i = v) ↔ margins := by
    constructor
    · intro h
      have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3; have h4 := h 4
      have h5 := h 5; have h6 := h 6; have h7 := h 7; have h8 := h 8; have h9 := h 9
      have h10 := h 10
      simp [reply, toll_table, table, Fin.sum_univ_ofNat, v] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
      dsimp only [margins, w]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
    · rintro ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ i
      dsimp only [w] at *; fin_cases i <;>
        simp [reply, toll_table, table, Fin.sum_univ_ofNat, v] <;> linarith
  have pure (j) : bilinPayoff toll q (StdSimplex.single j) = reply q j := by
    rw [bilinPayoff_eq_right]; simp [StdSimplex.weights_single, Finsupp.single_apply, reply]
  have right := (unit_network_value.2.2.2 q).2
  rw [certificate] at right
  have sums : ∑ j, strategy.weights j * v = ∑ j, strategy.weights j * reply q j :=
    (avg strategy v).trans right.symm
  have eq_of_lower (h : ∀ j, v ≤ reply q j) : ∀ i, reply q i = v := by
    have e := (sum_eq_sum_iff_of_le (s := univ) (fun i _ =>
      mul_le_mul_of_nonneg_left (h i) (weight_pos i).le)).mp sums
    exact fun i => ((mul_left_cancel₀ (weight_pos i).ne' (e i (mem_univ i))).symm)
  have eq_of_upper (h : ∀ j, reply q j ≤ v) : ∀ i, reply q i = v := by
    have e := (sum_eq_sum_iff_of_le (s := univ) (fun i _ =>
      mul_le_mul_of_nonneg_left (h i) (weight_pos i).le)).mp sums.symm
    exact fun i => mul_left_cancel₀ (weight_pos i).ne' (e i (mem_univ i))
  constructor
  · exact ⟨fun h => iffEq.mp (eq_of_lower fun j => (h _).trans_eq (pure j)),
      fun h p => (equalize q (iffEq.mpr h) p).ge⟩
  · exact ⟨fun h => iffEq.mp (eq_of_upper fun j => ((flip ..).trans (pure j)).symm.le.trans (h _)),
      fun h p => ((flip ..).trans (equalize q (iffEq.mpr h) p)).le⟩

end MathlibExt.GameTheory.ElevenRouteTolls
