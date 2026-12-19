/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic

/-!
# Two simultaneous English auctions with public outcomes

Prices are announced in increasing rounds. Both bidders answer for both open items before
any result of that round is revealed. With two bidders, an item can remain open only when
both stayed. Otherwise it closes permanently, at the posted price if exactly one stayed.
A strategy can use the earlier public boards. Values are fixed and additive, so there are
no private signals or economies from owning the two items together.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, §14.1, p. 233 (single-item English rule), and Exercise 16.2, p. 297 (two simultaneous auctions and fixed values). The finite public-history convention is specified here; the strategic comparison and numerical outcomes are proved here.
-/

@[expose] public section

namespace MathlibExt.GameTheory.SimultaneousEnglish

/-- **State of one English auction with two bidders.**
An item is open with both bidders active, closed with no sale, or sold to a specified bidder
at a recorded price. Bidder and item labels are Boolean, with false denoting the first label.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, §14.1, p. 233 (ascending price until one bidder remains). The board states and the treatment of double exits are specified here; their consequences are proved here. -/
inductive Lot where
  | live
  | unsold
  | sold (bidder : Bool) (price : ℝ)

/-- **Public-history bidding plan for two clocks.**
At an announced price, a plan reads the previously recorded prices and resulting boards
(newest first), the current board, and the item label. It returns whether to stay on that
item. Answers on items already closed have no effect. Neither bidder sees any current-round
answer before submitting its own. The comparisons below start with empty history and two open items.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Exercise 16.2, p. 297 (simultaneous English auctions). The information available to a plan and the results for this strategy space are specified and proved here. -/
abbrev Plan := List (ℝ × (Bool → Lot)) → (Bool → Lot) → ℝ → Bool → Bool

/-- **Single-round English allocation at the current price.**
Given the two stay/exit answers, an open item continues if both stay, is unsold if both exit,
and otherwise is sold to the only remaining bidder at the current price. A closed item
never changes hands and its price never changes.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, §14.1, p. 233 (purchase by the last willing bidder at the posted price). The simultaneous-answer and double-exit conventions and resulting histories are proved here. -/
def tick (p : ℝ) (a b : Bool) : Lot → Lot
  | .live => match a, b with
    | true, true => .live
    | true, false => .sold false p
    | false, true => .sold true p
    | false, false => .unsold
  | z => z

/-- **Simultaneous public board transition.**
Each item takes its two answers from the same pre-round history and board. Only after both
item decisions have been collected are the new owners and payments made public.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Exercise 16.2, p. 297 (two concurrent auctions). The round transition and its strategic consequences are formalized and proved here. -/
def round (A B : Plan) (h : List (ℝ × (Bool → Lot))) (s : Bool → Lot) (p : ℝ) : Bool → Lot :=
  fun j => tick p (A h s p j) (B h s p j) (s j)

/-- **Execution of simultaneous English clocks.**
Process a finite price schedule round by round, recording the price and post-round board in
the public history. If both bidders are still active on an item at the end of the schedule,
that item is unsold. The examples close both items before this terminal convention matters.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Exercise 16.2, p. 297 (simultaneous English auctions). This finite posted-price execution, history and terminal convention are defined here and the outcome comparisons are proved here. -/
def run (A B : Plan) (h : List (ℝ × (Bool → Lot))) (s : Bool → Lot) : List ℝ → (Bool → Lot)
  | [] => fun j => match s j with | .live => .unsold | z => z
  | p :: ps => let u := round A B h s p; run A B ((p, u) :: h) u ps

/-- **Straightforward truthful stay-or-exit plan.**
At each open item, stay exactly at prices not exceeding the bidder's fixed value for that
item. The plan is independent of history; at equality it stays. For additive values this
uses the same marginal value regardless of which other item the bidder has already won.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, §14.1.1, p. 234 (single-item value cutoff), and Exercise 16.2, p. 297 (truthful bidding question). The inclusive convention and the fixed-value simultaneous comparison are proved here. -/
noncomputable def cutoff (v : Bool → ℝ) : Plan := fun _ _ p j => decide (p ≤ v j)

/-- **Realized additive utility net of payments.**
For the specified bidder, sum its values less the prices on its won items; a loss or no sale
contributes zero. All prices are paid by the designated winner only.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, §14.1.1, p. 234 (winner utility), and Exercise 16.2, p. 297 (additive item values). The two-item realized utility and the payoff comparisons are proved here. -/
noncomputable def utility (i : Bool) (v : Bool → ℝ) (s : Bool → Lot) : ℝ :=
  ∑ j : Bool, match s j with
    | .sold w p => if w = i then v j - p else 0
    | _ => 0

/-- **A rival strategy contingent on the other item's public sale.**
The second bidder keeps competing for the first item up to its value unless it has already
won the second. On the second it stays only below a chosen exit price and never above value.
This is one fixed strategy in both runs; its different first-item answers come from the
preceding board rather than observation of the other bidder's simultaneous answer.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Exercise 16.2, p. 297 asks about dominance but supplies no contingent strategy. This bounded response and its witness histories are constructed and proved here. -/
noncomputable def reactive (v : Bool → ℝ) (exit : ℝ) : Plan := fun _ s p j =>
  if j then decide (p < exit ∧ p ≤ v true) else
    match s true with
    | .sold true _ => false
    | _ => decide (p ≤ v false)

/-- **Unilateral withdrawal on the second item only.**
On the first item the bidder keeps the truthful value cutoff. It immediately exits the second
item and cannot reenter. This plan does not condition on any current or past rival action.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Exercise 16.2, p. 297 (truthfulness question). The deviation, including its scope on the first item, is constructed and proved here. -/
noncomputable def yieldSecond (v : Bool → ℝ) : Plan :=
  fun _ _ p j => if j then false else decide (p ≤ v false)

private def fresh : Bool → Lot := fun _ => .live
private def board (a b : Lot) : Bool → Lot := fun j => if j then b else a

private lemma finish (A B : Plan) (h : List (ℝ × (Bool → Lot))) (a b : Lot)
    (ha : a ≠ .live) (hb : b ≠ .live) (ps : List ℝ) : run A B h (board a b) ps = board a b := by
  induction ps generalizing h with
  | nil => funext j; cases j <;> cases a <;> cases b <;> simp_all [run, board]
  | cons p ps ih =>
    have same : round A B h (board a b) p = board a b := by
      funext j; cases j <;> cases a <;> cases b <;> simp_all [board, round, tick]
    rw [run, same, ih]

private lemma hold (a b : Bool → ℝ) (exit : ℝ) (ps : List ℝ)
    (low : ∀ p ∈ ps, p < exit) (av : ∀ j, exit ≤ a j) (bv : ∀ j, exit ≤ b j)
    (tail : List ℝ) (h : List (ℝ × (Bool → Lot))) :
    ∃ h', run (cutoff a) (reactive b exit) h fresh (ps ++ tail) =
      run (cutoff a) (reactive b exit) h' fresh tail := by
  induction ps generalizing h with
  | nil => exact ⟨h, rfl⟩
  | cons p ps ih =>
    have bound := low p (by simp)
    have next : round (cutoff a) (reactive b exit) h fresh p = fresh := by
      funext j; cases j <;> simp [round, cutoff, reactive, fresh, tick, bound,
        bound.le.trans (av _), bound.le.trans (bv _)]
    simp only [List.cons_append, run, next]; apply ih; intro z hz; exact low _ (by simp [hz])

/-- **A strict gain from conceding one item in simultaneous English auctions.**
After the opening price $l<r$, allow any finite list of prices strictly below the rival's
second-item exit price $r$, followed by $r$ and a final price $f$. Let $h$ be the first price
after the opening. Both bidders value each item at least at $r$; only the first bidder values
the first item at least at $f$. Truth then wins both items at $f,r$; yielding the second at
the opening buys only the first at $h$. The deviation gains $f+r-h-v_b$ for first bidder's
second-item value $v_b$. It is profitable exactly when that quantity is positive. Both items
sell in both histories. The identities need not assume equal price increments.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, §14.1, p. 233 and Exercise 16.2, p. 297 (ascending rule and two-item dominance question). This finite-schedule family, price identities, utility gap and condition for a strict gain are proved here. -/
theorem cross_item_gain (a b : Bool → ℝ) (l h r f : ℝ) (pre : List ℝ)
    (lo : l < r) (low : ∀ p ∈ pre, p < r)
    (prices : (pre ++ [r, f]).head? = some h)
    (av : ∀ j, r ≤ a j) (bv : ∀ j, r ≤ b j) (close : b false < f) (afford : f ≤ a false) :
    let ps := l :: (pre ++ [r, f]); let B := reactive b r
    let U := run (cutoff a) B [] (fun _ => .live) ps
    let D := run (yieldSecond a) B [] (fun _ => .live) ps
    U = (fun j => if j then .sold false r else .sold false f) ∧
      D = (fun j => if j then .sold true l else .sold false h) ∧
      utility false a D - utility false a U = f + r - h - a true ∧
      (utility false a U < utility false a D ↔ 0 < f + r - h - a true) := by
  intro ps B U D
  have nextPrice := List.eq_cons_of_mem_head? prices
  have rle : h ≤ r := by
    cases pre with
    | nil => exact le_of_eq (Option.some.inj prices).symm
    | cons x xs =>
      simp only [List.cons_append, List.head?_cons, Option.some.injEq] at prices
      exact prices ▸ (low x (by simp)).le
  have first : round (yieldSecond a) B [] fresh l = board .live (.sold true l) := by
    funext j; cases j <;> simp [round, yieldSecond, B, reactive, board, fresh, tick, lo,
      lo.le.trans (av _), lo.le.trans (bv _)]
  have dt (past : List (ℝ × (Bool → Lot))) :
      round (yieldSecond a) B past (board .live (.sold true l)) h =
        board (.sold false h) (.sold true l) := by
    funext j; cases j <;> simp [round, yieldSecond, B, reactive, board, tick, rle.trans (av _)]
  have truth : U = board (.sold false f) (.sold false r) := by
    obtain ⟨past, done⟩ := hold a b r (l :: pre) (by simpa [lo] using low) av bv [r, f] []
    change run (cutoff a) (reactive b r) [] fresh ((l :: pre) ++ [r, f]) = _; rw [done]
    have mid : round (cutoff a) (reactive b r) past fresh r = board .live (.sold false r) := by
      funext j; cases j <;> simp [round, cutoff, reactive, board, fresh, tick, av, bv]
    rw [run, mid]; have final (p : List (ℝ × (Bool → Lot))) :
        round (cutoff a) (reactive b r) p (board .live (.sold false r)) f =
          board (.sold false f) (.sold false r) := by
      funext j; cases j <;> simp [round, cutoff, reactive, board, tick, afford, not_le.mpr close]
    rw [run, final, finish _ _ _ _ _ (by simp) (by simp)]
  have dev : D = board (.sold false h) (.sold true l) := by
    change run (yieldSecond a) B [] fresh (l :: (pre ++ [r, f])) = _
    rw [run, first, nextPrice, run, dt,
      finish _ _ _ _ _ (by simp) (by simp)]
  have eq : utility false a D - utility false a U = f + r - h - a true := by
    rw [truth, dev]; simp [board, utility]; ring
  exact ⟨truth, dev, eq, by rw [← eq, sub_pos]⟩

/-- **Weak dominance at fixed additive values on a given price schedule.**
A plan for the first bidder is weakly dominant if, for every fixed plan of the second bidder,
its utility starting from both auctions open is at least that from any replacement plan.
Values are fixed throughout both executions; neither the rival's plan nor the prices change.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Exercise 16.2, p. 297 (dominance question). The complete-information, public-history version and its failure for the stated values are proved here. -/
def Dominant (v : Bool → ℝ) (ps : List ℝ) (A : Plan) : Prop := ∀ B D : Plan,
  utility false v (run D B [] (fun _ => .live) ps) ≤
    utility false v (run A B [] (fun _ => .live) ps)

/-- **Failure of truthful dominance at the exercise values on a common ascending grid.**
The first bidder values the items at three and two; the second values each at two. On the
common grid $1/4,3/4,5/4,7/4,9/4$ no posted price equals any individual item value. Truthful
cutoffs win both items for the first bidder, who earns one. Against the very same contingent
rival, conceding only the second item at the opening wins the first at $3/4$, giving utility
$9/4$. Neither bidder ever stays above value in either run, even off the realized histories.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Exercise 16.2, p. 297 (two additive valuations and dominance question). The grid, public response, both transcripts' final allocations and prices, and strict utility gain are constructed and proved here. -/
theorem exercise_witness : let a := fun j : Bool => if j then (2 : ℝ) else 3
    let b := fun _ : Bool => (2 : ℝ)
    let ps : List ℝ := [1 / 4, 3 / 4, 5 / 4, 7 / 4, 9 / 4]
    let B := reactive b (7 / 4)
    let U := run (cutoff a) B [] (fun _ => .live) ps
    let D := run (yieldSecond a) B [] (fun _ => .live) ps
    (U false = .sold false (9 / 4) ∧ U true = .sold false (7 / 4)) ∧
      (D false = .sold false (3 / 4) ∧ D true = .sold true (1 / 4)) ∧
      utility false a U = 1 ∧ utility false a D = 9 / 4 ∧ ¬Dominant a ps (cutoff a) ∧
      ∀ h s p j, (cutoff a h s p j = true → p ≤ a j) ∧
        (yieldSecond a h s p j = true → p ≤ a j) ∧ (B h s p j = true → p ≤ b j) := by
  intro a b ps B U D
  have A (j) : (7 / 4 : ℝ) ≤ a j := by cases j <;> norm_num [a]
  have cert := cross_item_gain a b (1 / 4) (3 / 4) (7 / 4) (9 / 4) [3 / 4, 5 / 4] (by norm_num)
    (by simp; norm_num) rfl A (fun _ => by norm_num [b]) (by norm_num [b]) (by norm_num [a])
  have u : U = board (.sold false (9 / 4)) (.sold false (7 / 4)) := cert.1
  have d : D = board (.sold false (3 / 4)) (.sold true (1 / 4)) := cert.2.1
  have uu : utility false a U = 1 := by rw [u]; norm_num [utility, a, board]
  have du : utility false a D = 9 / 4 := by rw [d]; norm_num [utility, a, board]
  refine ⟨⟨u ▸ rfl, u ▸ rfl⟩, ⟨d ▸ rfl, d ▸ rfl⟩, uu, du, ?_, ?_⟩
  · intro dom; have g := dom B (yieldSecond a); change utility false a D ≤ utility false a U at g
    linarith
  · intro h s p j; cases j <;> cases eq : s true <;> first
      | solve | simp [B, cutoff, yieldSecond, reactive, eq]
      | rename_i w price; cases w <;> simp [B, cutoff, yieldSecond, reactive, eq]

/-- **A strict deviation persists on arbitrarily fine uniform clocks.**
Use the two exercise valuations and let the price increment be $d=1/(n+2)$. Round $j$ posts
$(j+1/2)d$, starting at $j=0$ and ending at $j=2(n+2)$. The rival exits the second auction
at $2-d/2$. The truthful bidder earns one; conceding that item immediately earns $3-3d/2$.
The gain is at least $5/4$ on every such grid, so the counterexample is not an effect that
vanishes with smaller increments. No assertion about continuous-time bidding is needed.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Exercise 16.2, p. 297 (the two fixed valuations). The equally spaced finite-clock family, uniform lower bound and two realized utilities are proved here. -/
theorem fine_clocks (n : ℕ) : let d := 1 / ((n : ℝ) + 2)
    let price := fun j : ℕ => ((j : ℝ) + 1 / 2) * d
    let ps := (List.range (2 * n + 5)).map price
    let a := fun j : Bool => if j then (2 : ℝ) else 3
    let B := reactive (fun _ => 2) (2 - d / 2)
    let u := utility false a (run (cutoff a) B [] (fun _ => .live) ps)
    let v := utility false a (run (yieldSecond a) B [] (fun _ => .live) ps)
    ps.Pairwise (· < ·) ∧ u = 1 ∧ v = 3 - 3 * d / 2 ∧ (5 / 4 : ℝ) ≤ v - u ∧
      ¬ Dominant a ps (cutoff a) := by
  intro d price ps a B u v
  have dp : 0 < d := by dsimp [d]; positivity
  have mul : ((n : ℝ) + 2) * d = 1 := by dsimp [d]; field_simp
  have small : d ≤ 1 / 2 := by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) dp.le]
  have inc : StrictMono price := by
    intro i j h; apply mul_lt_mul_of_pos_right _ dp
    linarith only [show (i : ℝ) < j by exact_mod_cast h]
  let pre := (List.range (2 * n + 2)).map (fun j => price (j + 1))
  have seq : ps = price 0 :: (pre ++ [price (2 * n + 3), price (2 * n + 4)]) := by
    dsimp only [ps, pre]; rw [List.range_succ (n := 2 * n + 4), List.range_succ (n := 2 * n + 3),
      List.range_succ_eq_map (n := 2 * n + 2)]; simp [List.map_map, Function.comp_def]
  have first : (pre ++ [price (2 * n + 3), price (2 * n + 4)]).head? = some (price 1) := by
    dsimp [pre]; rw [List.range_succ_eq_map (n := 2 * n + 1)]; simp
  have r : price (2 * n + 3) = 2 - d / 2 := by dsimp [price]; push_cast; nlinarith only [mul]
  have f : price (2 * n + 4) = 2 + d / 2 := by dsimp [price]; push_cast; nlinarith only [mul]
  have val (j) : price (2 * n + 3) ≤ a j := by cases j <;> rw [r] <;> dsimp [a] <;> linarith
  have g := cross_item_gain a (fun _ => 2) (price 0) (price 1)
    (price (2 * n + 3)) (price (2 * n + 4))
    pre (inc (by omega)) (by
      intro x hx; obtain ⟨j, h, rfl⟩ := List.mem_map.mp hx
      apply inc; simp at h; omega) first val
    (fun _ => by rw [r]; linarith) (by rw [f]; linarith) (by rw [f]; dsimp [a]; linarith)
  have g1 := g.1; have g2 := g.2.1
  rw [← seq, r, f] at g1; rw [← seq, r] at g2
  have gu : u = 1 := by dsimp only [u, B]; rw [g1]; norm_num [utility, a]; ring
  have gv : v = 3 - 3 * d / 2 := by dsimp only [v, B]; rw [g2]; norm_num [utility, a, price]; ring
  refine ⟨List.pairwise_lt_range.map price (fun _ _ h => inc h), gu, gv, ?_, ?_⟩
  · linarith
  · intro dom; have h := dom B (yieldSecond a); change v ≤ u at h; linarith

private def contribution (v : ℝ) : Lot → ℝ
  | .sold false p => v - p
  | _ => 0

private lemma additive (v : Bool → ℝ) (s : Bool → Lot) :
    utility false v s = ∑ j, contribution (v j) (s j) := by
  apply Finset.sum_congr rfl; intro j _; cases s j with
  | live | unsold => rfl
  | sold i p => cases i <;> rfl

private noncomputable def best (v : ℝ) (reply : ℝ → Bool) : List ℝ → ℝ
  | [] => 0
  | p :: ps => if reply p then best v reply ps else max 0 (v - p)

private lemma best_nn (v : ℝ) (reply : ℝ → Bool) (ps : List ℝ) : 0 ≤ best v reply ps := by
  induction ps with | nil => rfl | cons p ps ih => rw [best]; split_ifs <;> grind

private lemma best_zero (v : ℝ) (reply : ℝ → Bool) (ps : List ℝ) (above : ∀ q ∈ ps, v ≤ q) :
    best v reply ps = 0 := by
  induction ps with
  | nil => rfl
  | cons q qs ih =>
    rw [best]; split_ifs
    · apply ih; intro z hz; exact above _ (by simp [hz])
    · exact max_eq_left (sub_nonpos.mpr (above q (by simp)))

private noncomputable def continuation (v : ℝ) (r : ℝ → Bool) (ps : List ℝ) (l : Lot) :=
  match l with | .live => best v r ps | z => contribution v z

private lemma one_step (v p : ℝ) (r : ℝ → Bool) (ps : List ℝ) (later : ∀ t ∈ ps, p ≤ t)
    (z : Lot) (action : Bool) :
    continuation v r ps (tick p action (r p) z) ≤ continuation v r (p :: ps) z ∧
      continuation v r ps (tick p (decide (p ≤ v)) (r p) z) = continuation v r (p :: ps) z := by
  cases z with
  | sold | unsold => exact ⟨le_rfl, rfl⟩
  | live =>
    have no (h : ¬ p ≤ v) : best v r ps = 0 :=
      best_zero _ _ _ (fun t ht => (le_of_not_ge h).trans (later t ht))
    cases ha : r p <;> cases action <;> by_cases h : p ≤ v <;>
      simp_all [tick, continuation, contribution, best, best_nn, sub_nonneg] <;> grind

/-- **Truthful cutoffs are optimal against independent posted-price responses.**
If the second bidder's answer on an open item depends only on its label and the current price,
then on every finite nondecreasing common price schedule the first bidder's truthful plan
weakly outperforms every history-dependent deviation at fixed additive values. The rival need
not bid truthfully. This restricted guarantee does not apply when the rival can condition its
answer on the earlier public sale of the other item.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, §14.1.1, p. 234 (single-item value cutoff), and Exercise 16.2, p. 297 (two-item dominance question). The conditional optimality against independent price responses, with arbitrary public-history unilateral deviations, is proved here. -/
theorem independent_response (v : Bool → ℝ) (r : Bool → ℝ → Bool) (ps : List ℝ)
    (increasing : ps.Pairwise (· ≤ ·)) (A : Plan) : let B : Plan := fun _ _ p j => r j p
    utility false v (run A B [] (fun _ => .live) ps) ≤
      utility false v (run (cutoff v) B [] (fun _ => .live) ps) := by
  intro B
  have cert (qs : List ℝ) (ord : qs.Pairwise (· ≤ ·)) (h : List (ℝ × (Bool → Lot)))
      (s : Bool → Lot) (j : Bool) :
      contribution (v j) (run A B h s qs j) ≤ continuation (v j) (r j) qs (s j) ∧
      contribution (v j) (run (cutoff v) B h s qs j) = continuation (v j) (r j) qs (s j) := by
    induction qs generalizing h s with
    | nil => cases z : s j <;> simp [run, z, continuation, contribution, best]
    | cons p qs ih =>
      obtain ⟨later, rest⟩ := List.pairwise_cons.mp ord
      have step := one_step (v j) p (r j) qs later (s j) (A h s p j)
      have lose := (ih rest ((p, round A B h s p) :: h) (round A B h s p)).1
      have win := (ih rest ((p, round (cutoff v) B h s p) :: h) (round (cutoff v) B h s p)).2
      exact ⟨lose.trans step.1, win.trans step.2⟩
  rw [additive, additive]; apply Finset.sum_le_sum; intro j _
  have h := cert ps increasing [] (fun _ => .live) j; exact h.1.trans_eq h.2.symm

/-- **Truthful cutoffs remain optimal against item-local history strategies.**
On a fixed strictly increasing common schedule, suppose the rival sees, for each item, only
that item's earlier price/outcome pairs and current status when choosing its answer there.
The rival may use the entire local history, not just a value cutoff. Against every such
plan, a bidder with additive values cannot profit by deviating, even if its own deviation
reads both public histories. In contrast, the counterexample uses the *other* item's sale.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, §14.1.1, p. 234 (single-item cutoff argument), and Exercise 16.2, p. 297 (simultaneous auctions). The projection of public histories and this distinct restricted-information best-response result are proved here. -/
theorem local_history_response (v : Bool → ℝ) (ps : List ℝ) (inc : ps.Pairwise (· < ·))
    (reply : Bool → List (ℝ × Lot) → Lot → ℝ → Bool) (D : Plan) :
    let B : Plan := fun h s p j => reply j (h.map fun z => (z.1, z.2 j)) (s j) p
    utility false v (run D B [] (fun _ => .live) ps) ≤
      utility false v (run (cutoff v) B [] (fun _ => .live) ps) := by
  intro B
  let r := fun j p => reply j (((ps.filter (· < p)).reverse).map fun x => (x, .live)) .live p
  let shadow : Plan := fun _ _ p j => r j p
  have replay (A : Plan) (qs : List ℝ) (h : List (ℝ × (Bool → Lot))) (s : Bool → Lot)
      (prefixEq : ps = (h.map Prod.fst).reverse ++ qs)
      (live : ∀ j, s j = .live → ∀ z ∈ h, z.2 j = .live) :
      run A B h s qs = run A shadow h s qs := by
    induction qs generalizing h s with
    | nil => rfl
    | cons p qs ih =>
      let past := (h.map Prod.fst).reverse
      have ord : (past ++ p :: qs).Pairwise (· < ·) := prefixEq ▸ inc
      obtain ⟨_, tailOrd, before⟩ := List.pairwise_append.mp ord
      have beforeP : past.filter (· < p) = past := List.filter_eq_self.mpr (fun z hz => by
        simpa using before z hz p (by simp))
      have afterP : qs.filter (· < p) = [] := List.filter_eq_nil_iff.mpr (fun z hz => by
        simpa using (List.pairwise_cons.mp tailOrd).1 z hz |>.not_gt)
      have prices : ps.filter (· < p) = past := by
        rw [prefixEq, List.filter_append]; simp [show (h.map Prod.fst).reverse = past from rfl,
          beforeP, afterP]
      have eq : round A B h s p = round A shadow h s p := by
        funext j; by_cases openLot : s j = .live
        · have localHist : h.map (fun z => (z.1, z.2 j)) =
              (h.map Prod.fst).map (fun x => (x, .live)) := by
            rw [List.map_map]; exact List.map_congr_left fun z hz =>
              congrArg (Prod.mk z.1) (live j openLot z hz)
          have hm : B h s p j = shadow h s p j := by
            simp only [B, shadow, r, prices, openLot, localHist, past, List.reverse_reverse]
          simp only [round, hm]
        · cases state : s j <;> simp_all [round, tick]
      rw [run, eq, run]; apply ih
      · simpa only [List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
          using prefixEq
      · intro j now z hz; rcases List.mem_cons.mp hz with rfl | prior
        · exact now
        · apply live j _ z prior
          cases state : s j <;> simp_all [round, tick]
  have whole (A : Plan) : run A B [] (fun _ => .live) ps = run A shadow [] (fun _ => .live) ps :=
    replay A ps [] _ (by simp) (by simp)
  rw [whole, whole]; exact independent_response v r ps (inc.imp (fun h => le_of_lt h)) D

end MathlibExt.GameTheory.SimultaneousEnglish
