/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GameTheory.StrategicGame
public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Data.Fin.VecNotation
import MathlibExt.GameTheory.Mechanisms.Vickrey
import Mathlib.Tactic

/-!
# Three sequential second-price laptop auctions

This is a fixed-value game. The two returning participants can buy repeatedly, but only their
first purchase contributes value. Earlier bids and hence payments remain part of the history.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Exercise 6.5, p. 136, specifies the participants, sale
rule, values and utility and asks for an equilibrium with three specified winners. The bid
domain, public bid-pair histories and deterministic tie priorities are specified here; the
plans, subgame perfection and payments are proved here.
-/

public section

namespace MathlibExt.GameTheory.LaptopAuctions

open scoped NNReal

private abbrev Pair := ℝ≥0 × ℝ≥0
private abbrev Ties := Fin 3 → Bool

/-- **Public positions of the three-auction game.**
The empty history precedes the first sale. After each sale both nonnegative real bids are
observed, in participant order $A,B$ then $C,D$ then $B,C$. With publicly fixed tie priorities
these bids determine winners and transfers. The terminal position retains all three pairs.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Exercise 6.5, p. 136, gives the pairings and describes history-contingent
bidding. The public bids, nonnegative bid domain and tie conventions are specified here. -/
inductive Position
  | start
  | second (h : ℝ≥0 × ℝ≥0)
  | last (h k : ℝ≥0 × ℝ≥0)
  | done (h k l : ℝ≥0 × ℝ≥0)

/-- **Winner and transfer in one two-bidder second-price sale.**
For a pair of nonnegative bids in left/right order, the Boolean result is true if left wins;
the price is the other bid. A strict higher bid wins; when the bids are equal, the supplied
Boolean chooses left if true and right otherwise. Exactly one participant receives the item.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Exercise 6.5, p. 136, gives the strict-bid winner and loser-bid pricing rule.
It does not prescribe equal-bid resolution; the arbitrary fixed priority is specified here. -/
@[expose] noncomputable def sale (t : Bool) (h : ℝ≥0 × ℝ≥0) : Bool × ℝ≥0 :=
  let win := if h.2 < h.1 then true else if h.1 < h.2 then false else t
  (win, if win then h.2 else h.1)

private abbrev Profile := Fin 4 → Position → ℝ≥0
private noncomputable abbrev won (t : Bool) (h : Pair) := (sale t h).1
private noncomputable def leftU (t : Bool) (v : ℝ≥0) (h : Pair) : ℝ :=
  if won t h then (v : ℝ) - (sale t h).2 else 0
private noncomputable def rightU (t : Bool) (v : ℝ≥0) (h : Pair) : ℝ :=
  if won t h then 0 else (v : ℝ) - (sale t h).2

/- One sale as a two-bidder Vickrey auction (`vickreyWinner`, `vickreyPrice`, `vickreyUtility`):
the real bids are ordered with the bidder holding tie priority at index `0`, so the least-index
tie-break of `vickreyWinner` is the sale's priority rule for either value of `t`. -/
private noncomputable def bids (t : Bool) (h : Pair) : Fin 2 → ℝ :=
  if t then ![(h.1 : ℝ), h.2] else ![(h.2 : ℝ), h.1]
private def leftIx (t : Bool) : Fin 2 := if t then 0 else 1
private def rightIx (t : Bool) : Fin 2 := if t then 1 else 0

private theorem vickrey_fin_two (x y : ℝ) :
    vickreyWinner ![x, y] = (if y ≤ x then 0 else 1) ∧
      vickreyPrice ![x, y] = (if y ≤ x then y else x) := by
  have w : vickreyWinner ![x, y] = (if y ≤ x then 0 else 1) := by
    split_ifs with hyx
    · apply Fin.le_zero_iff.mp
      apply Finset.min'_le
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro j; fin_cases j <;> simp [hyx]
    · have m := vickreyWinner_max ![x, y] 1
      revert m; generalize vickreyWinner ![x, y] = w; intro m
      fin_cases w
      · exact absurd (by simpa using m) hyx
      · rfl
  refine ⟨w, ?_⟩
  unfold vickreyPrice; rw [w]
  by_cases hyx : y ≤ x
  · have e : Finset.univ.erase (0 : Fin 2) = {1} := by decide
    simp [hyx, e]
  · have e : Finset.univ.erase (1 : Fin 2) = {0} := by decide
    simp [hyx, e]

/- The settlement used by `sale` is the Vickrey settlement of `bids`. -/
private theorem sale_vickrey (t : Bool) (h : Pair) :
    won t h = decide (vickreyWinner (bids t h) = leftIx t) ∧
      ((sale t h).2 : ℝ) = vickreyPrice (bids t h) := by
  obtain ⟨x, y⟩ := h
  cases t <;> simp only [bids, leftIx, won, Bool.false_eq_true, ↓reduceIte] <;>
    rw [(vickrey_fin_two _ _).1, (vickrey_fin_two _ _).2] <;>
    rcases lt_trichotomy x y with c | c | c <;> simp [sale, c, c.le, not_le.mpr, not_lt.mpr]

private theorem left_vickrey (t : Bool) (v : ℝ≥0) (h : Pair) :
    leftU t v h = vickreyUtility (v : ℝ) (bids t h) (leftIx t) := by
  unfold leftU vickreyUtility; rw [(sale_vickrey t h).1, ← (sale_vickrey t h).2]
  by_cases e : vickreyWinner (bids t h) = leftIx t <;> simp [e]

private theorem right_vickrey (t : Bool) (v : ℝ≥0) (h : Pair) :
    rightU t v h = vickreyUtility (v : ℝ) (bids t h) (rightIx t) := by
  unfold rightU vickreyUtility; rw [(sale_vickrey t h).1, ← (sale_vickrey t h).2]
  have : vickreyWinner (bids t h) = rightIx t ↔ ¬vickreyWinner (bids t h) = leftIx t := by
    generalize vickreyWinner (bids t h) = w; cases t <;> fin_cases w <;> decide
  have ne : leftIx t ≠ rightIx t := by cases t <;> decide
  by_cases e : vickreyWinner (bids t h) = leftIx t <;> simp [e, this, ne]

/- Truthful bidding is weakly dominant in each sale, by `vickrey_truthful_dominant`. -/
private theorem left_dom (t : Bool) (v : ℝ≥0) (h : Pair) : leftU t v h ≤ leftU t v (v, h.2) := by
  have u : Function.update (bids t h) (leftIx t) v = bids t (v, h.2) := by
    funext i; cases t <;> fin_cases i <;> simp [bids, leftIx]
  rw [left_vickrey, left_vickrey, ← u]; exact vickrey_truthful_dominant le_rfl _ _ _

private theorem right_dom (t : Bool) (v : ℝ≥0) (h : Pair) :
    rightU t v h ≤ rightU t v (h.1, v) := by
  have u : Function.update (bids t h) (rightIx t) v = bids t (h.1, v) := by
    funext i; cases t <;> fin_cases i <;> simp [bids, rightIx]
  rw [right_vickrey, right_vickrey, ← u]; exact vickrey_truthful_dominant le_rfl _ _ _

private noncomputable def bVal (t : Ties) (h : Pair) : ℝ≥0 := if won (t 0) h then 100 else 0
private noncomputable def cVal (t : Ties) (k : Pair) : ℝ≥0 := if won (t 1) k then 0 else 100

/-- **Total utility from a complete three-sale transcript.**
For the three pairs of submitted bids in the $AB,CD,BC$ sales, compute each bidder's payoff
in alphabetical index order. The first purchase gives that bidder its value ($1,100,100,99$
respectively); a second purchase gives no new value. Each sale won costs the other bid,
including an equal bid when the fixed priority awards a tie. A bidder losing throughout earns zero.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Exercise 6.5, p. 136, gives the single value for a laptop and subtraction of
all winning transfers. The incremental calculation under fixed tie priorities is defined here. -/
@[expose] noncomputable def terminalUtility (t : Fin 3 → Bool) (h k l : ℝ≥0 × ℝ≥0) : Fin 4 → ℝ :=
  let L (b : Bool) (v : ℝ≥0) (a : ℝ≥0 × ℝ≥0) := if (sale b a).1 then (v : ℝ) - (sale b a).2 else 0
  let R (b : Bool) (v : ℝ≥0) (a : ℝ≥0 × ℝ≥0) := if (sale b a).1 then 0 else (v : ℝ) - (sale b a).2
  let vb := if (sale (t 0) h).1 then 100 else 0
  let vc := if (sale (t 1) k).1 then 0 else 100
  ![L (t 0) 1 h, R (t 0) 100 h + L (t 2) vb l, L (t 1) 100 k + R (t 2) vc l, R (t 1) 99 k]

private noncomputable abbrev net := terminalUtility

private def firstBids (s : Profile) : Pair := (s 0 .start, s 1 .start)
private def midBids (s : Profile) (h : Pair) : Pair := (s 2 (.second h), s 3 (.second h))
private def lastBids (s : Profile) (h k : Pair) : Pair := (s 1 (.last h k), s 2 (.last h k))

/-- **Completing a sequence of public bid pairs.**
Fix a pure plan for each of $A,B,C,D$ assigning a nonnegative bid to each public position.
Keep the bids already observed and fill out the three successive pairs from the plans, in
$AB,CD,BC$ order. Within a sale both bids are selected from the same preceding history. The
complete transcript is returned unchanged if all three sales have already occurred.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Exercise 6.5, p. 136, describes the three pairings and bids contingent on
history. The explicit completion of an arbitrary public bid history is defined here. -/
@[expose] def transcript (s : Fin 4 → Position → ℝ≥0) (p : Position) :
    (ℝ≥0 × ℝ≥0) × (ℝ≥0 × ℝ≥0) × (ℝ≥0 × ℝ≥0) :=
  let mid (h) := (s 2 (.second h), s 3 (.second h))
  let last (h k) := (s 1 (.last h k), s 2 (.last h k))
  match p with
  | .done h k l => (h, k, l)
  | .last h k => (h, k, last h k)
  | .second h => (h, mid h, last h (mid h))
  | .start => let h := (s 0 .start, s 1 .start); (h, mid h, last h (mid h))

/-- **Strategic subgame at a public bid history.**
Agents $A,B,C,D$ (indices zero through three) value the first laptop they get at $1,100,100,99$
respectively; extra laptops have zero value and all winning payments are subtracted. Auctions
pair $A,B$, then $C,D$, then $B,C$. At a given position, bid pairs already in the public
history are held fixed. A pure plan chooses a nonnegative real bid after every public history;
only the two current participants' bids are used. Each winner pays the losing bid, with one
fixed left/right tie priority for each round. Utilities include sunk payments.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Exercise 6.5, p. 136, gives the pairings, second-price transfers and
unit-demand returns. This strategic subgame with unrestricted nonnegative real bids, public
bid histories and specified tie priorities is the formalization here. -/
@[expose] noncomputable def subgame (t : Fin 3 → Bool) (p : Position) :
    StrategicGame (Fin 4) (fun _ => Position → ℝ≥0) where
  payoff i s := let z := transcript s p; terminalUtility t z.1 z.2.1 z.2.2 i
  strategy_nonempty _ := inferInstance

private noncomputable abbrev V (t : Ties) (s : Profile) (p : Position) (i : Fin 4) :=
  (subgame t p).payoff i s

/-- **Contingent bids for the three-laptop equilibrium.**
With fixed tie priorities and pairings $A,B$ then $C,D$ then $B,C$, the opening bids are one
and zero. In round two $D$ bids 99; $C$ bids 100 if $A$ won and zero if $B$ won. In round
three each participant bids its incremental value, zero after a prior purchase and 100
otherwise. The plan is specified also after unexpected bids, using the actual earlier winners.
The values of dummy bids by inactive players have no effect.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Exercise 6.5, p. 136, asks to exhibit an equilibrium with winners $A,B,C$.
The contingent bids and choices at unreached histories are constructed here. -/
@[expose] noncomputable def policy (t : Fin 3 → Bool) (i : Fin 4) : Position → ℝ≥0
  | .start => if i = 0 then 1 else 0
  | .second h => if i = 2 then (if (sale (t 0) h).1 then 100 else 0) else if i = 3 then 99 else 0
  | .last h k => if i = 1 then (if (sale (t 0) h).1 then 100 else 0)
    else if i = 2 then (if (sale (t 1) k).1 then 0 else 100) else 0
  | .done _ _ _ => 0

-- The utility of bidding one's value, used to compute continuation values.
private theorem right_truth (t : Bool) (v z : ℝ≥0) :
    rightU t v (z,v) = max 0 ((v : ℝ) - z) := by
  rcases lt_trichotomy v z with h | h | h
  · simp [rightU, won, sale, h, h.le]
  · subst z; cases t <;> simp [rightU, won, sale]
  · simp [rightU, won, sale, h, h.not_gt, h.le]

private theorem last_pair (t : Ties) (h k : Pair) : lastBids (policy t) h k =
    (bVal t h, cVal t k) := by simp [lastBids, policy, bVal, cVal, won]

private abbrev Best (t : Ties) (p : Position) := ∀ (i : Fin 4) (z : Position → ℝ≥0),
  V t (Function.update (policy t) i z) p i ≤ V t (policy t) p i

private theorem last_best (t : Ties) (h k : Pair) : Best t (.last h k) := by
  intro i z; fin_cases i
  · rfl
  · change rightU _ 100 h + leftU _ _ _ ≤ rightU _ 100 h + leftU _ _ _
    rw [add_le_add_iff_left]
    exact left_dom (t 2) (bVal t h) (z (.last h k), cVal t k)
  · change leftU _ 100 k + rightU _ _ _ ≤ leftU _ 100 k + rightU _ _ _
    rw [add_le_add_iff_left]
    exact right_dom (t 2) (cVal t k) (bVal t h, z (.last h k))
  · rfl

private theorem c_cont (t : Ties) (h k : Pair) :
    V t (policy t) (.last h k) 2 = (100 - (bVal t h : ℝ)) + leftU (t 1) (bVal t h) k := by
  change leftU (t 1) 100 k + rightU (t 2) (cVal t k) (lastBids (policy t) h k) = _
  rw [last_pair, right_truth]; unfold leftU bVal cVal
  cases won (t 0) h <;> cases won (t 1) k <;> norm_num; ring

private theorem middle_pair (t : Ties) (h : Pair) : midBids (policy t) h = (bVal t h, 99) := by
  simp [midBids, policy, bVal, won]

private theorem mid_best (t : Ties) (h : Pair) : Best t (.second h) := by
  intro i z; let d := Function.update (policy t) i z; let k := midBids d h
  have tail := last_best t h k i z
  change V t d (.last h k) i ≤ V t (policy t) (.last h (midBids (policy t) h)) i
  refine tail.trans ?_
  fin_cases i
  · rfl
  · rfl
  · change V t (policy t) (.last h k) 2 ≤ V t (policy t) (.last h (midBids (policy t) h)) 2
    rw [c_cont, c_cont, middle_pair, add_le_add_iff_left]
    have e : k.2 = 99 := by simp [k, midBids, d, policy]
    have := left_dom (t 1) (bVal t h) k; rwa [e] at this
  · change rightU _ 99 k ≤ rightU _ 99 (midBids _ h)
    have e : k.1 = bVal t h := by simp [k, midBids, d, policy, bVal, won]
    have := right_dom (t 1) 99 k; rwa [e, ← middle_pair] at this

private theorem start_net (t : Ties) (i : Fin 4) :
    V t (policy t) .start i = ![1, 100, 1, 0] i := by
  fin_cases i <;> norm_num [V, subgame, transcript, terminalUtility, policy, sale]

private theorem ceiling (t : Ties) (h k l : Pair) :
    net t h k l 0 ≤ 1 ∧ net t h k l 1 ≤ 100 := by
  change leftU _ 1 h ≤ 1 ∧ rightU _ 100 h + leftU _ (bVal t h) l ≤ 100
  have h₀ := h.1.coe_nonneg; have h₁ := h.2.coe_nonneg; have h₂ := l.2.coe_nonneg
  unfold leftU rightU bVal
  cases won (t 0) h <;> cases won (t 2) l <;> norm_num; linarith

private theorem start_best (t : Ties) : Best t .start := by
  intro i z; fin_cases i
  · change V t _ .start 0 ≤ V t (policy t) .start 0
    rw [start_net]; let v := transcript (Function.update (policy t) 0 z) .start
    exact (ceiling t v.1 v.2.1 v.2.2).1
  · change V t _ .start 1 ≤ V t (policy t) .start 1
    rw [start_net]; let v := transcript (Function.update (policy t) 1 z) .start
    exact (ceiling t v.1 v.2.1 v.2.2).2
  · exact mid_best t (firstBids (policy t)) 2 z
  · exact mid_best t (firstBids (policy t)) 3 z

/-- **A subgame-perfect equilibrium of the three laptop sales.**
In a public sequence of second-price sales between $A,B$, then $C,D$, then $B,C$, values
$1,100,100,99$ respectively apply only to a player's first win. Bids are any nonnegative real
numbers. Fix either priority at each sale. The opening bids are $(1,0)$, $D$ bids 99, and $C$
bids 100 in round two after $A$ wins and zero after $B$ wins. In round three $B,C$ each bid
100 if still empty-handed, zero otherwise. After every possible public bid history, including
the empty history, these contingent strategies form a Nash equilibrium of the remaining game
against arbitrary changes of one player's entire plan. No uniqueness is asserted.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Exercise 6.5, p. 136, asks for an equilibrium with $A,B,C$ winning. It does
not prescribe these plans or a tie priority. The stronger verification at all public bid
histories for any fixed stage priorities and nonnegative real bids is proved here. -/
theorem equilibrium_everywhere (t : Fin 3 → Bool) (p : Position) :
    (subgame t p).IsNash (policy t) := by
  rw [StrategicGame.isNash_iff_update_le]; change Best t p
  cases p with
  | start => exact start_best t
  | second h => exact mid_best t h
  | last h k => exact last_best t h k
  | done h k l => exact fun _ _ => le_rfl

/-- **Equilibrium bids, winners, prices and utilities.**
For the three-laptop game with fixed values $1,100,100,99$ for $A,B,C,D$, unit demand and any
stage tie priorities, the displayed contingent profile induces bid pairs $(1,0),(100,99),(100,0)$
in participant order $AB,CD,BC$. The respective left bidders $A,C,B$ win at prices $0,99,0$;
none of these bids tie. The four net utilities in alphabetical order are $1,100,1,0$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Exercise 6.5, p. 136, specifies the values, timing and second-price rule and
requests the winning set $A,B,C$. The chronological bids, allocation, prices and payoffs of
this particular equilibrium are computed here. -/
theorem equilibrium_sales (t : Fin 3 → Bool) :
    let h := (policy t 0 .start, policy t 1 .start)
    let k := (policy t 2 (.second h), policy t 3 (.second h))
    let l := (policy t 1 (.last h k), policy t 2 (.last h k))
    h = (1,0) ∧ k = (100,99) ∧ l = (100,0) ∧ sale (t 0) h = (true,0) ∧
      sale (t 1) k = (true,99) ∧ sale (t 2) l = (true,0) ∧
      ∀ i, (subgame t .start).payoff i (policy t) = ![1,100,1,0] i := by
  dsimp only; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, start_net t⟩ <;> norm_num [policy, sale]

/-- **Returning winners pay for every purchase but receive the value only once.**
In the $AB,CD,BC$ three-sale game, take any complete history of nonnegative bid pairs and any
fixed tie priorities. For each of $B,C$, utility is 100 if the bidder won at least once and
zero otherwise, less the sum of its actual winning prices, including a second price if it
won twice. Losing an item entails no payment. At a complete history the plan cannot change
the bids or their settlements.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Exercise 6.5, p. 136, states the single value and cumulative winning
payments. Their equality to the formal game utilities at every terminal history under the
fixed-priority convention is verified here. -/
theorem returning_payoffs (t : Fin 3 → Bool) (h k l : ℝ≥0 × ℝ≥0) (s : Fin 4 → Position → ℝ≥0) :
    let x := sale (t 0) h; let y := sale (t 1) k; let z := sale (t 2) l
    (subgame t (.done h k l)).payoff 1 s =
      (if !x.1 || z.1 then 100 else 0) - (if x.1 then 0 else (x.2 : ℝ)) -
      (if z.1 then (z.2 : ℝ) else 0) ∧
    (subgame t (.done h k l)).payoff 2 s =
      (if y.1 || !z.1 then 100 else 0) - (if y.1 then (y.2 : ℝ) else 0) -
      (if z.1 then 0 else (z.2 : ℝ)) := by
  dsimp only
  change rightU _ 100 h + leftU _ (bVal t h) l = _ ∧
    leftU _ 100 k + rightU _ (cVal t k) l = _
  unfold leftU rightU bVal cVal; dsimp only [won]
  rcases Bool.eq_false_or_eq_true (sale (t 0) h).1 with ha | ha <;>
    rcases Bool.eq_false_or_eq_true (sale (t 1) k).1 with hb | hb <;>
    rcases Bool.eq_false_or_eq_true (sale (t 2) l).1 with hc | hc <;>
    constructor <;> norm_num [ha, hb, hc] <;> ring

end MathlibExt.GameTheory.LaptopAuctions
