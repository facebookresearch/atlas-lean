/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.GameTheory.SingleMindedGreedyBound
meta import CSLibExt.GameTheory.SingleMindedGreedy
meta import CSLibExt.GameTheory.SingleMindedGreedyBound
public import CSLibExt.GameTheory.SingleMindedPayment
public import MathlibExt.GameTheory.MechanismDesign.MaximalInRange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Capstone: defend two mechanisms by running the library

Teaching consumer of the library; it adds no library theorem. Every value below is computed by
the production definitions or derived from production theorems; no value is taken from a test.

**Part I** reruns the greedy single-minded auction of Lehmann, O'Callaghan and Shoham on two
goods `a = 0`, `b = 1` with bids `6` on `{a, b}`, `4` on `{a}`, `4` on `{b}`, fixed priority
`[0, 1, 2]`. The scan order and the winners are evaluated by the kernel over exact rationals and
transferred to the real bids through `scanOrder_eq_insertionSort` and `insertionSort_congr`:
the ranking keys of the real bids are the casts of the rational ones. The critical price
`4 √2` is then derived from the executed removal run (`blockers`, `losPrice`), and the general
threshold theorems decide every deviation.

**Part II** is a finite moving-menu witness, different from the library's singleton-menu
example: three alternatives, two-element menus, one agent. The rule maximizes reported welfare
exactly inside every menu, the menu moves with the report, and a lie gains `4` at Groves price
`0`. With the menu frozen to a fixed range the same lie gains nothing.
-/

namespace AlgorithmicMechanismDesign.Capstone

open Function Finset
open scoped List
open Cslib.GameTheory.SingleMinded
open MathlibExt.GameTheory.MechanismDesign.SingleMindedBlocker

/-! ## Part I: the greedy bundle auction -/

section Transfer

variable {ι G : Type*}

/-- Ranking keys of cast bids are the casts of the rational keys. -/
theorem rankKey_cast (r : ι → Finset G) (b : ι → ℚ) (i : ι) :
    rankKey r (fun j => (b j : ℝ)) i = ((rankKey r b i : ℚ) : ℝ) := by
  simp [rankKey]

theorem outranks_cast_iff (r : ι → Finset G) (b : ι → ℚ) (i j : ι) :
    Outranks r (fun k => (b k : ℝ)) i j ↔ Outranks r b i j := by
  simp only [Outranks, rankKey_cast, Rat.cast_le]

/-- The scan order of the real bids is the scan order of the rational bids. -/
theorem scanOrder_cast (r : ι → Finset G) (b : ι → ℚ) (l : List ι) :
    scanOrder r (fun k => (b k : ℝ)) l = scanOrder r b l := by
  rw [scanOrder_eq_insertionSort, scanOrder_eq_insertionSort]
  exact insertionSort_congr fun x _ y _ => outranks_cast_iff r b x y

variable [DecidableEq G] [DecidableEq ι]

omit [DecidableEq ι] in
theorem winners_cast (r : ι → Finset G) (b : ι → ℚ) (l : List ι) :
    winners r (fun k => (b k : ℝ)) l = winners r b l := by
  simp only [winners, scanOrder_cast]

omit [DecidableEq ι] in
theorem welfare_cast (b : ι → ℚ) (S : Finset ι) :
    welfare (fun k => (b k : ℝ)) S = ((welfare b S : ℚ) : ℝ) := by
  simp [welfare]

theorem greedyWelfare_cast (r : ι → Finset G) (b : ι → ℚ) (l : List ι) :
    greedyWelfare r (fun k => (b k : ℝ)) l = ((greedyWelfare r b l : ℚ) : ℝ) := by
  simp only [greedyWelfare, winners_cast, welfare_cast]

theorem optWelfare_cast (r : ι → Finset G) (b : ι → ℚ) (l : List ι) :
    optWelfare r (fun k => (b k : ℝ)) l = ((optWelfare r b l : ℚ) : ℝ) := by
  apply le_antisymm
  · obtain ⟨S, hS, hf, he⟩ := exists_optWelfare_eq r (fun k => (b k : ℝ)) l
    rw [he, welfare_cast]
    exact_mod_cast welfare_le_optWelfare r b l hS hf
  · obtain ⟨S, hS, hf, he⟩ := exists_optWelfare_eq r b l
    rw [he, ← welfare_cast]
    exact welfare_le_optWelfare r _ l hS hf

end Transfer

/-- Requests: bidder `0` wants `{a, b}`, bidders `1` and `2` want `{a}` and `{b}`. -/
def req : Fin 3 → Finset (Fin 2) := ![{0, 1}, {0}, {1}]

/-- The reported bids, as exact rationals. -/
def bidQ : Fin 3 → ℚ := ![6, 4, 4]

/-- The same bids as reals, the field in which prices with `√2` live. -/
noncomputable def bid : Fin 3 → ℝ := fun i => (bidQ i : ℝ)

/-- The fixed priority, chosen before any report. -/
def order : List (Fin 3) := [0, 1, 2]

theorem order_nodup : order.Nodup := by decide

/-- The rank comparison `36 > 16 · 2` of `6²/2` against `4²/1`, as the cross-multiplication of
`rankKey_le_rankKey_iff_mul`, evaluated by the kernel. -/
theorem whole_outranks_single :
    ¬ rankKey req bidQ 0 ≤ rankKey req bidQ 1 ∧
      bidQ 1 * |bidQ 1| * (req 0).card < bidQ 0 * |bidQ 0| * (req 1).card := by
  decide +kernel

/-- The chosen allocation: only the whole bundle wins. -/
theorem winners_eq : winners req bid order = [0] := by
  rw [show bid = fun i => (bidQ i : ℝ) from rfl, winners_cast]
  decide +kernel

theorem allocation_eq :
    allocation req bid order 0 = {0, 1} ∧ allocation req bid order 1 = ∅ ∧
      allocation req bid order 2 = ∅ := by
  refine ⟨allocation_eq_of_mem _ _ _ (by rw [winners_eq]; simp), ?_, ?_⟩ <;>
    exact allocation_eq_empty _ _ _ (by rw [winners_eq]; decide)

/-- Welfare of the chosen outcome: `6`. -/
theorem greedyWelfare_eq : greedyWelfare req bid order = 6 := by
  rw [show bid = fun i => (bidQ i : ℝ) from rfl, greedyWelfare_cast,
    show greedyWelfare req bidQ order = 6 by decide +kernel]
  norm_num

/-- The optimum over all eight bidder sets: `8`, attained by the two singletons. -/
theorem optWelfare_eq : optWelfare req bid order = 8 := by
  rw [show bid = fun i => (bidQ i : ℝ) from rfl, optWelfare_cast,
    show optWelfare req bidQ order = 8 by decide +kernel]
  norm_num

theorem singletons_optimal : IsFeasible req {1, 2} ∧ welfare bid {1, 2} = 8 := by
  refine ⟨by decide, ?_⟩
  rw [show bid = fun i => (bidQ i : ℝ) from rfl, welfare_cast,
    show welfare bidQ {1, 2} = 8 by decide +kernel]
  norm_num

/-- The square-root welfare bound on this market (LOS, J. ACM, Thm. 7.2): `8 ≤ √2 · 6`. -/
theorem opt_le_sqrt_two_mul_greedy : (8 : ℝ) ≤ √2 * 6 := by
  have h := optWelfare_le_sqrt_card_mul_greedyWelfare req bid order (by decide)
    (fun i _ => by fin_cases i <;> norm_num [bid, bidQ])
  rwa [optWelfare_eq, greedyWelfare_eq, Fintype.card_fin, Nat.cast_ofNat] at h

/-- The removal run, without the whole bundle: both singletons win. -/
theorem winners_erase : winners req bid (order.erase 0) = [1, 2] := by
  rw [show bid = fun i => (bidQ i : ℝ) from rfl, winners_cast]
  decide +kernel

theorem blockers_eq : blockers req bid order 0 {0, 1} = [1, 2] := by
  rw [blockers, winners_erase]
  decide

theorem score_singletons : score req bid 1 = 4 ∧ score req bid 2 = 4 := by
  have h1 : (req 1).card = 1 := by decide
  have h2 : (req 2).card = 1 := by decide
  constructor <;> simp [score, h1, h2, bid, bidQ]

/-- **The critical price**, derived from the executed removal run: the largest blocker score
`4` times `√|{a, b}| = √2`. -/
theorem losPrice_eq : losPrice req bid order 0 {0, 1} = 4 * √2 := by
  rw [losPrice, price, blockers_eq]
  simp [blockerScore, score_singletons.1, score_singletons.2]

theorem sqrt_two_bounds : (5 : ℝ) / 4 < √2 ∧ √2 < 3 / 2 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-- The price lies strictly between the losing report `5` and the true value `6`. -/
theorem five_lt_price_lt_six : (5 : ℝ) < 4 * √2 ∧ 4 * √2 < 6 := by
  constructor <;> linarith [sqrt_two_bounds.1, sqrt_two_bounds.2]

/-- The winner pays the price, not the displaced welfare `8`. -/
theorem losPayment_eq : losPayment req bid order 0 = 4 * √2 := by
  have h : (0 : Fin 3) ∈ winners req bid order := by rw [winners_eq]; simp
  simp only [losPayment, h, ↓reduceIte]
  exact losPrice_eq

/-- **Equality follows the fixed priority.** Bidding exactly `4 √2` ties the score `4` of both
blockers, and bidder `0` precedes both, so it wins. -/
theorem wins_at_price :
    (0 : Fin 3) ∈ winners (update req 0 {0, 1}) (update bid 0 (4 * √2)) order := by
  rw [← losPrice_eq]
  refine (losPrice_mem_winners_iff order_nodup (by decide) (by decide)).mpr ?_
  intro j hj _
  rw [blockers_eq] at hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl <;> (unfold Precedes order; decide)

/-- With the opposite priority the same equal bid loses: the tie rule, not the value, decides. -/
theorem loses_at_price_reversed :
    (0 : Fin 3) ∉ winners (update req 0 {0, 1}) (update bid 0 (4 * √2)) [1, 2, 0] := by
  have hb : blockers req bid [1, 2, 0] 0 {0, 1} = [1, 2] := by
    rw [blockers, show ([1, 2, 0] : List (Fin 3)).erase 0 = order.erase 0 by decide,
      winners_erase]
    decide
  have hp : losPrice req bid [1, 2, 0] 0 {0, 1} = 4 * √2 := by
    rw [losPrice, price, hb]
    simp [blockerScore, score_singletons.1, score_singletons.2]
  rw [← hp]
  intro hw
  have := (losPrice_mem_winners_iff (by decide) (by decide) (by decide)).mp hw 1
    (by rw [hb]; simp) (by rw [hb]; simp [blockerScore, score_singletons.1, score_singletons.2])
  exact absurd this (by unfold Precedes; decide)

/-- A report of `5 < 4 √2` loses. -/
theorem loses_at_five : (0 : Fin 3) ∉ winners (update req 0 {0, 1}) (update bid 0 5) order :=
  notMem_winners_of_lt_losPrice order_nodup (by decide) (by decide) (by norm_num)
    (by rw [losPrice_eq]; exact five_lt_price_lt_six.1)

/-- A report of `7 > 4 √2` still wins, and the payment does not move. -/
theorem wins_at_seven : (0 : Fin 3) ∈ winners (update req 0 {0, 1}) (update bid 0 7) order ∧
    losPayment (update req 0 {0, 1}) (update bid 0 7) order 0 = 4 * √2 := by
  have h : (0 : Fin 3) ∈ winners (update req 0 {0, 1}) (update bid 0 7) order :=
    mem_winners_of_losPrice_lt order_nodup (by decide) (by decide)
      (by rw [losPrice_eq]; linarith [five_lt_price_lt_six.2])
  refine ⟨h, ?_⟩
  simp only [losPayment, h, ↓reduceIte, update_self, losPrice_update order_nodup]
  exact losPrice_eq

theorem update_req_self : update req 0 {0, 1} = req := by
  rw [show ({0, 1} : Finset (Fin 2)) = req 0 from rfl, update_eq_self]

theorem update_bid_self : update bid 0 6 = bid := by
  rw [show (6 : ℝ) = bid 0 by norm_num [bid, bidQ], update_eq_self]

/-- Truthful utility of the true type `({a, b}, 6)`: `6 - 4 √2 > 0`. -/
theorem truthful_utility :
    losUtility (update req 0 {0, 1}) (update bid 0 6) order 0 {0, 1} 6 = 6 - 4 * √2 ∧
      0 < 6 - 4 * √2 := by
  refine ⟨?_, by linarith [five_lt_price_lt_six.2]⟩
  rw [update_req_self, update_bid_self, losUtility, allocation_eq.1,
    MathlibExt.GameTheory.MechanismDesign.SingleMinded.value_of_subset (by decide),
    losPayment_eq]

/-- **The actual deviation.** Underbidding `5` loses the bundle and pays nothing: utility `0`,
strictly below the truthful `6 - 4 √2`. -/
theorem underbid_utility :
    losUtility (update req 0 {0, 1}) (update bid 0 5) order 0 {0, 1} 6 = 0 ∧
      losUtility (update req 0 {0, 1}) (update bid 0 5) order 0 {0, 1} 6 <
        losUtility (update req 0 {0, 1}) (update bid 0 6) order 0 {0, 1} 6 := by
  have h0 : losUtility (update req 0 {0, 1}) (update bid 0 5) order 0 {0, 1} 6 = 0 := by
    rw [losUtility, allocation_eq_empty _ _ _ loses_at_five, losPayment_of_notMem loses_at_five,
      MathlibExt.GameTheory.MechanismDesign.SingleMinded.value_of_not_subset (by decide)]
    simp
  refine ⟨h0, ?_⟩
  rw [h0, truthful_utility.1]
  exact truthful_utility.2

/-- **Do not copy the density multiplier.** LOS Definition 10.1 is printed for the density score
`b / |S|`. Its multiplier `|S|` applied to the same blockers (density `4` each) would charge `8`,
more than the true value `6`, whereas the square-root price `4 √2` is below `6`. -/
theorem density_multiplier_overcharges :
    blockerScore (fun j => bid j / (req j).card) (blockers req bid order 0 {0, 1}) *
        ((({0, 1} : Finset (Fin 2)).card : ℕ) : ℝ) = 8 ∧
      losPrice req bid order 0 {0, 1} < 6 := by
  have h1 : (req 1).card = 1 := by decide
  have h2 : (req 2).card = 1 := by decide
  have h01 : ({0, 1} : Finset (Fin 2)).card = 2 := by decide
  refine ⟨?_, by rw [losPrice_eq]; exact five_lt_price_lt_six.2⟩
  rw [blockers_eq, h01]
  simp [blockerScore, h1, h2, bid, bidQ]
  norm_num

/-- The removal run prices the subrequest `{a}` at the score `4` of its one blocker. -/
theorem losPrice_single : losPrice req bid order 0 {0} = 4 := by
  have hb : blockers req bid order 0 {0} = [1] := by rw [blockers, winners_erase]; decide
  rw [losPrice, price, hb]
  simp [blockerScore, score_singletons.1]

/-- **A request deviation.** Reporting only `{a}` at `6` wins `{a}` at price `4`, but `{a}`
alone is worth nothing to a bidder who needs `{a, b}`: utility `-4`. -/
theorem shrink_utility : losUtility (update req 0 {0}) (update bid 0 6) order 0 {0, 1} 6 = -4 := by
  have hw : (0 : Fin 3) ∈ winners (update req 0 {0}) (update bid 0 6) order :=
    mem_winners_of_losPrice_lt order_nodup (by decide) (by decide)
      (by rw [losPrice_single]; norm_num)
  have hpay : losPayment (update req 0 {0}) (update bid 0 6) order 0 = 4 := by
    simp only [losPayment, hw, ↓reduceIte, update_self, losPrice_update order_nodup]
    exact losPrice_single
  rw [losUtility, allocation_eq_of_mem _ _ _ hw, update_self,
    MathlibExt.GameTheory.MechanismDesign.SingleMinded.value_of_not_subset (by decide), hpay]
  norm_num

/-- On this market, no nonempty request paired with a nonnegative bid yields more than the
truthful utility `6 − 4√2`. -/
theorem no_profitable_report (S : Finset (Fin 2)) (hS : S.Nonempty) (b : ℝ) (hb : 0 ≤ b) :
    losUtility (update req 0 S) (update bid 0 b) order 0 {0, 1} 6 ≤ 6 - 4 * √2 :=
  truthful_utility.1 ▸
    losUtility_le_truthful order_nodup (by decide) (by decide) hS (by norm_num) hb

/-! ## Part II: a finite moving-menu witness -/

namespace MovingMenu

open MathlibExt.GameTheory.MechanismDesign

/-- The menu moves with the report: if the report values alternative `0` at least as much as
alternative `2`, the menu is `{1, 2}`; otherwise it is `{0, 1}`. -/
noncomputable def menu (v : Unit → Fin 3 → ℝ) : Set (Fin 3) :=
  if v () 2 ≤ v () 0 then {1, 2} else {0, 1}

/-- Exact maximization inside the current menu. Ties select `2` in `{1, 2}` and `0` in `{0, 1}`. -/
noncomputable def rule (v : Unit → Fin 3 → ℝ) : Fin 3 :=
  if v () 2 ≤ v () 0 then (if v () 1 ≤ v () 2 then 2 else 1)
  else (if v () 1 ≤ v () 0 then 0 else 1)

theorem rule_ties :
    rule (fun _ ↦ ![1, 1, 5]) = 0 ∧ rule (fun _ ↦ ![5, 1, 1]) = 2 := by
  norm_num [rule]

theorem welfare_unit (v : Unit → Fin 3 → ℝ) (a : Fin 3) : VCG.welfare v a = v () a := by
  simp [VCG.welfare]

/-- The rule maximizes reported welfare in every menu. -/
theorem rule_isMaximalInMenu : MaximalInRange.IsMaximalInMenu menu rule := by
  intro v
  simp only [menu, rule, welfare_unit]
  split_ifs with h1 h2 h3 <;>
    refine ⟨by simp, fun a ha => ?_⟩ <;>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha <;>
    rcases ha with rfl | rfl <;> linarith

/-- True values `0, 1, 5` for the three alternatives. -/
def truth : Unit → Fin 3 → ℝ := fun _ => ![0, 1, 5]

/-- The lie raises alternative `0` to `5`, which moves the menu. -/
def lie : Fin 3 → ℝ := ![5, 1, 5]

theorem rule_truth : rule truth = 1 := by norm_num [rule, truth]

theorem rule_lie : rule (update truth () lie) = 2 := by norm_num [rule, lie]

theorem menu_truth : menu truth = {0, 1} := by norm_num [menu, truth]

theorem menu_lie : menu (update truth () lie) = {1, 2} := by norm_num [menu, lie]

/-- With one agent, Groves payments with zero pivots are zero. -/
theorem groves_zero (f : (Unit → Fin 3 → ℝ) → Fin 3) (v : Unit → Fin 3 → ℝ) :
    VCG.grovesPayment f (fun _ _ ↦ 0) v () = 0 := by
  simp [VCG.grovesPayment, VCG.othersWelfare]

/-- **The lie pays.** Truth: alternative `1`, utility `1`. Lie: alternative `2`, utility `5`. -/
theorem profitable_lie :
    truth () (rule truth) - VCG.grovesPayment rule (fun _ _ ↦ 0) truth () = 1 ∧
      truth () (rule (update truth () lie)) -
        VCG.grovesPayment rule (fun _ _ ↦ 0) (update truth () lie) () = 5 := by
  rw [groves_zero, groves_zero, rule_truth, rule_lie]
  norm_num [truth]

theorem not_isIncentiveCompatible :
    ¬ VCG.IsIncentiveCompatible rule (VCG.grovesPayment rule (fun _ _ ↦ 0)) := by
  intro h
  have := h () truth lie
  rw [profitable_lie.1, profitable_lie.2] at this
  norm_num at this

/-- The zero pivots ignore the own report, so the failure is the moving menu. -/
example : VCG.IndependentOfOwn (fun (_ : Unit) (_ : Unit → Fin 3 → ℝ) ↦ (0 : ℝ)) :=
  fun _ _ _ ↦ rfl

/-- No fixed range makes this rule maximal in range: both `1` and `2` would be in it, and the
truthful profile values `2` more. -/
theorem not_isMaximalInRange {R : Set (Fin 3)} (f : (Unit → Fin 3 → ℝ) → R)
    (hf : ∀ v, (f v : Fin 3) = rule v) : ¬ MaximalInRange.IsMaximalInRange R f := by
  intro h
  have h2 : (2 : Fin 3) ∈ R := by rw [← rule_lie, ← hf]; exact (f _).2
  have := h truth ⟨2, h2⟩
  rw [hf, rule_truth, welfare_unit, welfare_unit] at this
  norm_num [truth] at this

/-- **Contrast: freeze the menu.** The same maximizer on the fixed range `{1, 2}`. -/
noncomputable def fixedRule (v : Unit → Fin 3 → ℝ) : Fin 3 := if v () 1 ≤ v () 2 then 2 else 1

theorem fixedRule_isMaximalInMenu :
    MaximalInRange.IsMaximalInMenu (fun _ ↦ ({1, 2} : Set (Fin 3))) fixedRule := by
  intro v
  simp only [fixedRule, welfare_unit]
  split_ifs with h <;>
    refine ⟨by simp, fun a ha => ?_⟩ <;>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha <;>
    rcases ha with rfl | rfl <;> linarith

/-- On the fixed range the library theorem rules out every gain, including from `lie`. -/
theorem fixed_lie_unprofitable :
    truth () (fixedRule (update truth () lie)) -
        VCG.grovesPayment fixedRule (fun _ _ ↦ 0) (update truth () lie) () ≤
      truth () (fixedRule truth) - VCG.grovesPayment fixedRule (fun _ _ ↦ 0) truth () :=
  (fixedRule_isMaximalInMenu.isMaximalInRange).grovesPayment_truthful (fun _ _ _ ↦ rfl) () truth lie

theorem fixedRule_truth : fixedRule truth = 2 := by norm_num [fixedRule, truth]

end MovingMenu

-- Winners, their welfare, and the optimum for the capstone market.
#eval (winners req bidQ order, greedyWelfare req bidQ order, optWelfare req bidQ order)

end AlgorithmicMechanismDesign.Capstone
