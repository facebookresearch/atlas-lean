/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.CombinatorialAuctionAscending
import MathlibExt.GameTheory.MechanismDesign.CombinatorialAuctionGrandBundle
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Price exercises: myopic bidding, price shifts and nonnegative values

Three worked boundaries for item prices.

* **Truthful myopic bidding is not dominant in the ascending auction.** The rule is the
  ascending auction `AscendingAuction.Step` with tick size `ε = 1 / 2`, run under a fixed public
  schedule. Try the first bidder, in order `0`, `1`, whose held bundle is not demanded at its
  ask prices. That bidder takes the first demanded strict superset of its holdings in the order
  `{0, 1}`, `{0}`, `{1}`, `∅`. If no such bundle exists, the state is unchanged; the schedule
  does not try the other bidder. Every actual move is a legal bid (`scheduleStep_step`). For
  arbitrary reports the schedule can stay put even in a nonterminal state. In the worked runs,
  bidder `0` has additive value `5` per good and bidder `1` is unit demand with value `4`
  (Blumrosen and Nisan, Example 11.32). If bidder `0` bids truthfully it wins both goods at
  price `7 / 2` each, for utility `3`. If it instead bids as if it valued only good `0` at `5`,
  the auction stops after two bids with bidder `0` holding good `0` at price `1 / 2`, for true
  utility `9 / 2`. Payments are the public prices of the held goods at termination. This is a
  statement about this auction under this schedule; it does not say that no mechanism is
  truthful.
* **A uniform price shift is not a free normalization.** A single good worth `1` is demanded
  at price `0` but not at price `2`, where only the empty bundle is demanded.
* **Normalized monotone values are nonnegative**, and monotonicity cannot be dropped: a
  normalized valuation worth `-1` on the good is a counterexample.

## References

* Liad Blumrosen and Noam Nisan, "Combinatorial Auctions", Chapter 11 of *Algorithmic Game
  Theory*, Cambridge University Press, 2007: Definition 11.17, §11.7.1, Figure 11.3 and
  Example 11.32.
-/

@[expose] public section

namespace MathlibExt.GameTheory.MechanismDesign.CombinatorialAuction.PriceExercises

open Finset AscendingAuction

/-! ### The ascending auction under a fixed public schedule -/

/-- Auction states with two bidders and two goods. -/
abbrev St := State (Fin 2) (Fin 2)

/-- Twice the ask price of good `j` for bidder `i` at tick size `1 / 2`, in ticks. -/
def askTicks (s : St) (i j : Fin 2) : ℕ := s.ticks j + if j ∈ s.held i then 0 else 1

theorem askPrice_half (s : St) (i : Fin 2) :
    askPrice (1 / 2) s i = fun j => (askTicks s i j : ℝ) / 2 := by
  funext j
  simp only [askPrice, price, askTicks]
  split_ifs <;> push_cast <;> ring

/-- Demand at tick size `1 / 2` for natural-valued valuations, checked in integers. -/
def demandedB (w : Fin 2 → Finset (Fin 2) → ℕ) (s : St) (i : Fin 2) (D : Finset (Fin 2)) :
    Bool :=
  decide (∀ T : Finset (Fin 2), 2 * (w i T : ℤ) - ∑ j ∈ T, (askTicks s i j : ℤ) ≤
    2 * (w i D : ℤ) - ∑ j ∈ D, (askTicks s i j : ℤ))

theorem demandedB_iff (w : Fin 2 → Finset (Fin 2) → ℕ) (s : St) (i : Fin 2)
    (D : Finset (Fin 2)) :
    demandedB w s i D = true ↔ D ∈ demand (fun T => (w i T : ℝ)) (askPrice (1 / 2) s i) := by
  rw [askPrice_half, demandedB, decide_eq_true_iff]
  unfold demand
  simp only [Set.mem_ofPred_eq]
  refine forall_congr' fun T => ?_
  rw [← Int.cast_le (R := ℝ)]
  push_cast
  rw [← Finset.sum_div, ← Finset.sum_div]
  constructor <;> intro h <;> linarith

/-- **Tie policy.** Return the first demanded strict superset of the held bundle in the order
`{0, 1}`, `{0}`, `{1}`, `∅`, or `none` if there is no such superset. -/
def pick (w : Fin 2 → Finset (Fin 2) → ℕ) (s : St) (i : Fin 2) : Option (Finset (Fin 2)) :=
  [({0, 1} : Finset (Fin 2)), {0}, {1}, ∅].find? fun D =>
    demandedB w s i D && decide (s.held i ⊆ D) && decide (D ≠ s.held i)

/-- **Priority.** Try the first bidder in order `0`, `1` whose held bundle is not demanded.
Return `none` if both holdings are demanded or if `pick` fails for the selected bidder. -/
def move (w : Fin 2 → Finset (Fin 2) → ℕ) (s : St) : Option (Fin 2 × Finset (Fin 2)) :=
  if demandedB w s 0 (s.held 0) then
    if demandedB w s 1 (s.held 1) then none else (pick w s 1).map ((1 : Fin 2), ·)
  else (pick w s 0).map ((0 : Fin 2), ·)

/-- One round executes the selected bid, or leaves the state unchanged if `move` returns `none`. -/
def next (w : Fin 2 → Finset (Fin 2) → ℕ) (s : St) : St :=
  match move w s with
  | some (i, D) => bid s i D
  | none => s

/-- The state after `n` rounds of the schedule from the initial state. -/
def run (w : Fin 2 → Finset (Fin 2) → ℕ) (n : ℕ) : St := (next w)^[n] initial

/-- Every move of the schedule is a bid of the ascending auction. -/
theorem scheduleStep_step (w : Fin 2 → Finset (Fin 2) → ℕ) (s : St)
    (h : (move w s).isSome) :
    Step (fun i T => (w i T : ℝ)) (1 / 2) s (next w s) := by
  obtain ⟨⟨i, D⟩, hm⟩ := Option.isSome_iff_exists.mp h
  have hpick : pick w s i = some D := by
    unfold move at hm
    split_ifs at hm <;> simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hm <;>
      obtain ⟨D', hD', rfl, rfl⟩ := hm <;> exact hD'
  have hp := List.find?_some hpick
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
  obtain ⟨⟨hd, hsub⟩, hne⟩ := hp
  refine ⟨i, D, (demandedB_iff w s i D).mp hd, hsub, hne, ?_⟩
  simp only [next, hm]

/-- Runs of the schedule that move at every round are runs of the auction. -/
theorem reflTransGen_run (w : Fin 2 → Finset (Fin 2) → ℕ) (n : ℕ)
    (h : ∀ k < n, (move w (run w k)).isSome) :
    Relation.ReflTransGen (Step (fun i T => (w i T : ℝ)) (1 / 2)) initial (run w n) := by
  induction n with
  | zero => exact .refl
  | succ n ih =>
    refine .tail (ih fun k hk => h k (by omega)) ?_
    have hrun : run w (n + 1) = next w (run w n) := Function.iterate_succ_apply' _ _ _
    rw [hrun]
    exact scheduleStep_step w _ (h n (by omega))

/-- A state where both held bundles are demanded is terminal. -/
theorem isTerminal_of_demandedB (w : Fin 2 → Finset (Fin 2) → ℕ) (s : St)
    (h0 : demandedB w s 0 (s.held 0) = true) (h1 : demandedB w s 1 (s.held 1) = true) :
    IsTerminal (fun i T => (w i T : ℝ)) (1 / 2) s := by
  intro i
  fin_cases i
  · exact (demandedB_iff w s 0 _).mp h0
  · exact (demandedB_iff w s 1 _).mp h1

/-- Bidder `0` values only the pair, at `2`; bidder `1` values any bundle containing good `0`
at `4`. Other bundle values are zero. -/
private def pairProfile (i : Fin 2) (S : Finset (Fin 2)) : ℕ :=
  if i = 0 then (if S = univ then 2 else 0) else (if 0 ∈ S then 4 else 0)

/-- After four legal bids, bidder `0` holds good `1` but demands only the empty bundle.
The bidder has priority but no demanded extension: the schedule stays put without clearing. -/
example : let s := run pairProfile 4
    Relation.ReflTransGen (Step (fun i T => (pairProfile i T : ℝ)) (1 / 2)) initial s ∧
      s.held 0 = {1} ∧ (∀ T, demandedB pairProfile s 0 T = true ↔ T = ∅) ∧
      ¬ IsTerminal (fun i T => (pairProfile i T : ℝ)) (1 / 2) s ∧
      pick pairProfile s 0 = none ∧ move pairProfile s = none ∧ next pairProfile s = s := by
  dsimp only
  have hm : move pairProfile (run pairProfile 4) = none := by decide +kernel
  refine ⟨reflTransGen_run _ _ (by decide +kernel), by decide +kernel, by decide +kernel,
    ?_, by decide +kernel, hm, by simp [next, hm]⟩
  intro ht
  have hd := (demandedB_iff pairProfile _ _ _).2 (ht 0)
  have hn : demandedB pairProfile (run pairProfile 4) 0 ((run pairProfile 4).held 0) = false :=
    by decide +kernel
  simp [hn] at hd

/-- **True values.** Bidder `0` is additive with value `5` per good; bidder `1` is unit demand
with value `4`. -/
def trueValue (i : Fin 2) (S : Finset (Fin 2)) : ℕ :=
  if i = 0 then 5 * S.card else if S.Nonempty then 4 else 0

/-- **Reported values.** Bidder `0` reports value `5` for good `0` only; bidder `1` is truthful.
The report is additive, hence a legal gross substitutes report. -/
def reportValue (i : Fin 2) (S : Finset (Fin 2)) : ℕ :=
  if i = 0 then (if 0 ∈ S then 5 else 0) else trueValue 1 S

theorem reportValue_normalized_monotone (i : Fin 2) :
    reportValue i ∅ = 0 ∧ ∀ S T : Finset (Fin 2), S ⊆ T → reportValue i S ≤ reportValue i T := by
  revert i
  decide

/-- Bidder `0`'s utility at true values when the auction stops at `s`, paying the public prices
of its held goods. -/
noncomputable def utility0 (s : St) : ℝ :=
  (trueValue 0 (s.held 0) : ℝ) - ∑ j ∈ s.held 0, price (1 / 2) s j

/-- **Truthful run.** Thirteen bids; bidder `0` ends with both goods at `7 / 2` each. -/
theorem truthful_run :
    Relation.ReflTransGen (Step (fun i T => (trueValue i T : ℝ)) (1 / 2)) initial
        (run trueValue 13) ∧
      IsTerminal (fun i T => (trueValue i T : ℝ)) (1 / 2) (run trueValue 13) ∧
      (run trueValue 13).held 0 = univ ∧ (run trueValue 13).held 1 = ∅ ∧
      (run trueValue 13).ticks 0 = 7 ∧ (run trueValue 13).ticks 1 = 7 := by
  refine ⟨reflTransGen_run _ _ (by decide +kernel),
    isTerminal_of_demandedB _ _ (by decide +kernel) (by decide +kernel),
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- **Misreported run.** Two bids; bidder `0` ends with good `0`, bidder `1` with good `1`,
each at `1 / 2`. -/
theorem misreport_run :
    Relation.ReflTransGen (Step (fun i T => (reportValue i T : ℝ)) (1 / 2)) initial
        (run reportValue 2) ∧
      IsTerminal (fun i T => (reportValue i T : ℝ)) (1 / 2) (run reportValue 2) ∧
      (run reportValue 2).held 0 = {0} ∧ (run reportValue 2).held 1 = {1} ∧
      (run reportValue 2).ticks 0 = 1 ∧ (run reportValue 2).ticks 1 = 1 := by
  refine ⟨reflTransGen_run _ _ (by decide +kernel),
    isTerminal_of_demandedB _ _ (by decide +kernel) (by decide +kernel),
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- Both runs have stopped: further rounds of the schedule change nothing. -/
theorem move_run_eq_none : move trueValue (run trueValue 13) = none ∧
    move reportValue (run reportValue 2) = none := by
  constructor <;> decide +kernel

theorem utility0_truthful : utility0 (run trueValue 13) = 3 := by
  obtain ⟨-, -, h0, -, t0, t1⟩ := truthful_run
  have hu : (univ : Finset (Fin 2)) = {0, 1} := by decide
  simp only [utility0, h0, trueValue, hu, price, ↓reduceIte]
  rw [sum_pair (by decide), t0, t1]
  norm_num

theorem utility0_misreport : utility0 (run reportValue 2) = 9 / 2 := by
  obtain ⟨-, -, h0, -, t0, -⟩ := misreport_run
  simp only [utility0, h0, trueValue, price, ↓reduceIte, sum_singleton, card_singleton, t0]
  norm_num

/-- **Truthful bidding is not dominant in this ascending auction.** Against the same truthful
opponent and the same public schedule, bidder `0` gains `3 / 2` by reporting demand for one
good only. -/
theorem truthful_not_dominant :
    utility0 (run trueValue 13) < utility0 (run reportValue 2) := by
  rw [utility0_truthful, utility0_misreport]
  norm_num

/-! ### A uniform price shift changes demand -/

/-- A single good worth `1`. -/
def singleGood (S : Finset Unit) : ℝ := if S.Nonempty then 1 else 0

/-- At price `0` the good is demanded and the empty bundle is not. -/
theorem singleGood_demand_zero :
    {()} ∈ demand singleGood (fun _ => 0) ∧ ∅ ∉ demand singleGood (fun _ => 0) := by
  refine ⟨fun T => ?_, fun h => ?_⟩
  · unfold singleGood
    split_ifs <;> simp_all
  · have := h {()}
    norm_num [singleGood] at this

/-- After raising every price by `2`, the good is not demanded and the empty bundle is. -/
theorem singleGood_demand_two :
    {()} ∉ demand singleGood (fun _ => 2) ∧ ∅ ∈ demand singleGood (fun _ => 2) := by
  refine ⟨fun h => ?_, fun T => ?_⟩
  · have := h ∅
    norm_num [singleGood] at this
  · have hT : T = ∅ ∨ T = {()} := by
      rcases T.eq_empty_or_nonempty with h | ⟨⟨⟩, h⟩
      · exact .inl h
      · exact .inr (eq_singleton_iff_unique_mem.mpr ⟨h, fun _ _ => rfl⟩)
    rcases hT with rfl | rfl <;> norm_num [singleGood]

/-- Demand is not invariant under adding the same amount to every price. -/
theorem demand_not_shift_invariant :
    ¬ ∀ (c : ℝ) (p : Unit → ℝ), demand singleGood (fun j => p j + c) = demand singleGood p := by
  intro h
  have := h 2 (fun _ => 0)
  simp only [zero_add] at this
  exact singleGood_demand_two.1 (this ▸ singleGood_demand_zero.1)

/-! ### Normalization and free disposal give nonnegative values -/

/-- The library’s nonnegativity result applies to normalized monotone valuations. -/
example {M : Type*} (v : Finset M → ℝ) (h0 : v ∅ = 0) (hmono : Monotone v) (S : Finset M) :
    0 ≤ v S :=
  nonneg_of_monotone hmono h0 S

/-- A normalized valuation worth `-1` on the good. -/
def negativeGood (S : Finset Unit) : ℝ := if S.Nonempty then -1 else 0

/-- Without monotonicity, normalization alone allows a negative value. -/
theorem negativeGood_counterexample :
    negativeGood ∅ = 0 ∧ ¬ Monotone negativeGood ∧ negativeGood {()} < 0 := by
  refine ⟨by simp [negativeGood], fun h => ?_, by norm_num [negativeGood]⟩
  have := h (empty_subset ({()} : Finset Unit))
  norm_num [negativeGood] at this

end MathlibExt.GameTheory.MechanismDesign.CombinatorialAuction.PriceExercises
