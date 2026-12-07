/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import Domains.Economics.BinaryContracts
import Domains.Economics.ImplementableAction
import DomainsTest.Economics.AdditiveContracts
import DomainsTest.Economics.HiddenAction
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Contract theory: supplementary solved exercises

These examples use the same outcome-only wage and bundle models as the course.
Failure is outcome `0` and success is outcome `1` in `Fin 2`. In the fair-coin
exercise, failure and success are `false` and `true` instead.
-/

namespace ContractTheory.Extensions

open Convexity
open Domains.Economics.BinaryContracts (linearWage payment_fin_two)
open Domains.Economics.HiddenAction (Model)
open DomainsTest.Economics.HiddenAction
  (project bonus payments boundary favorable_boundary zero_bonus)
open MathlibExt.Economics.ExpectedUtility

/-- Week 4: changing from the zero wage to `(0, 2)` raises expected payments by `1/2`
under low effort and `3/2` under high effort, in the order predicted by revealed preference. -/
theorem exercise04_revealedPaymentGains :
    project.payment (bonus 2) false - project.payment (bonus 0) false = 1 / 2 ∧
      project.payment (bonus 2) true - project.payment (bonus 0) true = 3 / 2 ∧
      (1 / 2 : ℝ) ≤ 3 / 2 := by
  have hL : project.payment (bonus 2) false - project.payment (bonus 0) false = 1 / 2 := by
    rw [(payments (bonus 2)).1, (payments (bonus 0)).1]
    norm_num [bonus]
  have hH : project.payment (bonus 2) true - project.payment (bonus 0) true = 3 / 2 := by
    rw [(payments (bonus 2)).2, (payments (bonus 0)).2]
    norm_num [bonus]
  have h := project.revealed_payment_difference boundary.2.1
    (project.selected_of_strict zero_bonus.1).1
  exact ⟨hL, hH, by simpa only [hL, hH] using h⟩

/-- Week 4: with the same outcome law, a strictly more expensive action is never a best
response to any outcome wage, regardless of what other actions are available. -/
theorem exercise04_sameLaw_higherCost_not_bestResponse {A O : Type*} [Fintype O]
    (M : Model A O) {x y : A} (hlaw : M.law x = M.law y) (hcost : M.cost x < M.cost y)
    (w : O → ℝ) : ¬ M.BestResponse w y := by
  intro hy
  have h := (M.bestResponse_iff w y).mp hy x
  have hpay : M.payment w x = M.payment w y := by
    simp only [Model.payment, hlaw]
  rw [hpay, sub_self] at h
  exact (not_le_of_gt hcost) (sub_nonpos.mp h)

private theorem fairCoin_payoffs (M : Model (Fin 3) Bool)
    (hcoin : M.law 0 = mix (1 / 2) (by norm_num) (by norm_num)
      (StdSimplex.single false) (StdSimplex.single true))
    (hfail : M.law 1 = StdSimplex.single false) (hsuccess : M.law 2 = StdSimplex.single true)
    (hzero : M.cost 1 = 0) (hone : M.cost 2 = 1) (w : Bool → ℝ) :
    M.agentUtility w 0 = (w false + w true) / 2 - M.cost 0 ∧
      M.agentUtility w 1 = w false ∧ M.agentUtility w 2 = w true - 1 := by
  simp only [Model.agentUtility, Model.payment, hcoin, hfail, hsuccess, expectedUtility_mix,
    expectedUtility_single, hzero, hone, sub_zero, and_true]
  ring

/-- Week 5: the fair-coin action is weakly implementable exactly up to cost `1/2`.
The nonnegative wage `(0, 1)` works throughout that region. -/
theorem exercise05_fairCoin_weak_iff (M : Model (Fin 3) Bool)
    (hcoin : M.law 0 = mix (1 / 2) (by norm_num) (by norm_num)
      (StdSimplex.single false) (StdSimplex.single true))
    (hfail : M.law 1 = StdSimplex.single false) (hsuccess : M.law 2 = StdSimplex.single true)
    (hzero : M.cost 1 = 0) (hone : M.cost 2 = 1) :
    M.WeaklyImplementable 0 ↔ M.cost 0 ≤ 1 / 2 := by
  constructor
  · rintro ⟨w, _, h⟩
    obtain ⟨ht, hf, hs⟩ := fairCoin_payoffs M hcoin hfail hsuccess hzero hone w
    have h₁ := h 1
    have h₂ := h 2
    rw [hf, ht] at h₁
    rw [hs, ht] at h₂
    linarith
  · intro hc
    let w : Bool → ℝ := fun o => if o then 1 else 0
    obtain ⟨ht, hf, hs⟩ := fairCoin_payoffs M hcoin hfail hsuccess hzero hone w
    refine ⟨w, fun o => ?_, fun j => ?_⟩
    · cases o <;> norm_num [w]
    · fin_cases j
      · exact le_rfl
      · change M.agentUtility w 1 ≤ M.agentUtility w 0
        rw [hf, ht]
        norm_num [w]
        linarith
      · change M.agentUtility w 2 ≤ M.agentUtility w 0
        rw [hs, ht]
        norm_num [w]
        linarith

/-- Week 5: strict implementation of the fair-coin target needs cost strictly below `1/2`.
At equality the same wage only weakly implements the target. -/
theorem exercise05_fairCoin_strict_iff (M : Model (Fin 3) Bool)
    (hcoin : M.law 0 = mix (1 / 2) (by norm_num) (by norm_num)
      (StdSimplex.single false) (StdSimplex.single true))
    (hfail : M.law 1 = StdSimplex.single false) (hsuccess : M.law 2 = StdSimplex.single true)
    (hzero : M.cost 1 = 0) (hone : M.cost 2 = 1) :
    (∃ w : Bool → ℝ, Model.LimitedLiability w ∧ M.StrictlyImplements w 0) ↔
      M.cost 0 < 1 / 2 := by
  constructor
  · rintro ⟨w, _, h⟩
    obtain ⟨ht, hf, hs⟩ := fairCoin_payoffs M hcoin hfail hsuccess hzero hone w
    have h₁ := h 1 (by decide)
    have h₂ := h 2 (by decide)
    rw [hf, ht] at h₁
    rw [hs, ht] at h₂
    linarith
  · intro hc
    let w : Bool → ℝ := fun o => if o then 1 else 0
    obtain ⟨ht, hf, hs⟩ := fairCoin_payoffs M hcoin hfail hsuccess hzero hone w
    refine ⟨w, fun o => ?_, fun j hj => ?_⟩
    · cases o <;> norm_num [w]
    · fin_cases j
      · exact (hj rfl).elim
      · change M.agentUtility w 1 < M.agentUtility w 0
        rw [hf, ht]
        norm_num [w]
        linarith
      · change M.agentUtility w 2 < M.agentUtility w 0
        rw [hs, ht]
        norm_num [w]
        linarith

/-- Week 5: a rival can match the target at the same cost even though a cheaper rival with
that same law rules out weak implementation. Both rivals here are degenerate lotteries. -/
theorem exercise05_equalCost_match_not_sufficient :
    ∃ M : Model (Fin 3) Unit, M.law 1 = M.law 0 ∧ M.cost 1 = M.cost 0 ∧
      M.law 2 = M.law 0 ∧ M.cost 2 < M.cost 0 ∧ ¬ M.WeaklyImplementable 0 := by
  let M : Model (Fin 3) Unit :=
    { law := fun _ => StdSimplex.single ()
      cost := fun i => if i = 2 then 0 else 1
      cost_nonneg := fun i => by split <;> norm_num
      reward := fun _ => 0 }
  have cheaper : M.cost 2 < M.cost 0 := by norm_num [M]
  refine ⟨M, rfl, by norm_num [M], rfl, cheaper, ?_⟩
  rintro ⟨w, _, hw⟩
  exact exercise04_sameLaw_higherCost_not_bestResponse M (x := 2) (y := 0) rfl cheaper w hw

/-- Week 7: a half share of the project's realized reward is the threshold bonus.
High effort is selected and earns the principal `3/2`. -/
theorem exercise07_projectHalfShare :
    project.Selected (linearWage project (1 / 2)) true ∧
      project.profit (linearWage project (1 / 2)) true = 3 / 2 := by
  have hw : linearWage project (1 / 2) = bonus 2 := by
    funext o
    fin_cases o <;> norm_num [linearWage, project, bonus]
  rw [hw]
  obtain ⟨_, _, _, _, _, hprofit⟩ := boundary
  exact ⟨favorable_boundary.1, hprofit⟩

/-- Week 8: the success-probability gap scales the wage spread. Weak implementation
includes the threshold and strict implementation excludes it. Nonnegative normalized laws
and nonnegative costs are already built into `Model`. -/
theorem exercise08_binaryThresholds (M : Model Bool (Fin 2)) (hcost : M.cost false = 0)
    (hp : (M.law false).weights 1 < (M.law true).weights 1) (w : Fin 2 → ℝ) :
    let d := (M.law true).weights 1 - (M.law false).weights 1
    (M.BestResponse w true ↔ M.cost true / d ≤ w 1 - w 0) ∧
      (M.StrictlyImplements w true ↔ M.cost true / d < w 1 - w 0) := by
  let d := (M.law true).weights 1 - (M.law false).weights 1
  have hd : 0 < d := sub_pos.mpr hp
  have hu : M.agentUtility w true - M.agentUtility w false =
      d * (w 1 - w 0) - M.cost true := by
    simp only [Model.agentUtility, payment_fin_two, hcost, d]
    ring
  have hweak : M.BestResponse w true ↔ M.agentUtility w false ≤ M.agentUtility w true := by
    refine ⟨fun h => h false, fun h j => ?_⟩
    cases j
    · exact h
    · exact le_rfl
  have hstrict : M.StrictlyImplements w true ↔ M.agentUtility w false < M.agentUtility w true := by
    refine ⟨fun h => h false (by decide), fun h j hj => ?_⟩
    cases j
    · exact h
    · exact (hj rfl).elim
  change (_ ↔ M.cost true / d ≤ _) ∧ (_ ↔ M.cost true / d < _)
  constructor
  · rw [hweak, ← sub_nonneg, hu, sub_nonneg, div_le_iff₀ hd, mul_comm d]
  · rw [hstrict, ← sub_pos, hu, sub_pos, div_lt_iff₀ hd, mul_comm d]

/-- Week 8: among all nonnegative wages that weakly implement high effort, the
minimum high-effort payment is the high success probability times the threshold spread.
The zero-failure threshold bonus attains it, also when the high effort cost is zero. -/
theorem exercise08_minimumPayment (M : Model Bool (Fin 2)) (hcost : M.cost false = 0)
    (hp : (M.law false).weights 1 < (M.law true).weights 1) :
    let p := (M.law true).weights 1
    let b := M.cost true / (p - (M.law false).weights 1)
    (∀ w : Fin 2 → ℝ, Model.LimitedLiability w → M.BestResponse w true →
      p * b ≤ M.payment w true) ∧
      Model.LimitedLiability (bonus b) ∧ M.BestResponse (bonus b) true ∧
      bonus b 0 = 0 ∧ M.payment (bonus b) true = p * b := by
  let p := (M.law true).weights 1
  let b := M.cost true / (p - (M.law false).weights 1)
  have hb : 0 ≤ b := div_nonneg (M.cost_nonneg true) (sub_pos.mpr hp).le
  constructor
  · intro w hLL hBR
    have hs : b ≤ w 1 - w 0 := (exercise08_binaryThresholds M hcost hp w).1.mp hBR
    have hmul := mul_le_mul_of_nonneg_left hs ((M.law true).weights_nonneg 1)
    rw [payment_fin_two]
    exact hmul.trans (le_add_of_nonneg_left (hLL 0))
  · refine ⟨?_, ?_, by simp [bonus], ?_⟩
    · intro o
      unfold bonus
      split
      · exact le_rfl
      · exact hb
    · apply (exercise08_binaryThresholds M hcost hp (bonus b)).1.mpr
      change b ≤ bonus b 1 - bonus b 0
      simp [bonus]
    · rw [payment_fin_two]
      simp [bonus]

/-- Week 8 edge case: when both effort costs vanish, the all-zero wage is a
minimum-payment weak implementation, but not a strict implementation. -/
theorem exercise08_zeroCost (M : Model Bool (Fin 2)) (hcost : M.cost false = 0)
    (hhigh : M.cost true = 0) (hp : (M.law false).weights 1 < (M.law true).weights 1) :
    Model.LimitedLiability (bonus 0) ∧ M.BestResponse (bonus 0) true ∧
      ¬ M.StrictlyImplements (bonus 0) true ∧ M.payment (bonus 0) true = 0 ∧
      ∀ w : Fin 2 → ℝ, Model.LimitedLiability w → M.BestResponse w true → 0 ≤ M.payment w true := by
  have h := exercise08_minimumPayment M hcost hp
  simp only [hhigh, zero_div, mul_zero] at h
  obtain ⟨hmin, hLL, hBR, _, hpay⟩ := h
  refine ⟨hLL, hBR, ?_, hpay, hmin⟩
  simpa [hhigh, bonus] using (exercise08_binaryThresholds M hcost hp (bonus 0)).2

/-- Week 13: in the repeated-threshold and endpoint example, the maximizing half
share earns `1/4`, whereas the endpoint share earns zero. -/
theorem exercise13_repeatedThresholdProfit :
    let m := DomainsTest.Economics.AdditiveContracts.equalAndEndpoint
    m.optimalShare = 1 / 2 ∧ m.shareProfit (1 / 2) = 1 / 4 ∧ m.shareProfit 1 = 0 := by
  decide +kernel

/-- The two Week 14 items when a single agent can choose any bundle. -/
private def bundledItems : Domains.Economics.AdditiveContracts.Model 2 ℚ where
  weight i := if i = 0 then 1 / 5 else 1 / 2
  itemCost i := if i = 0 then 1 / 10 else 1 / 4
  weight_nonneg := by decide +kernel
  weight_sum_le_one := by decide +kernel
  itemCost_pos := by decide +kernel

/-- Week 14: a single agent on a half share chooses both items under favorable tie-breaking,
yielding profit `7/20`. In the separate team exercise `additive_full_team_profit_solution`,
each agent must receive its own half bonus and the full team yields zero profit. -/
theorem exercise14_singleAgentBundleProfit :
    bundledItems.Selected (1 / 2) Finset.univ ∧
      bundledItems.profit (1 / 2) Finset.univ = 7 / 20 := by
  have hreply : bundledItems.thresholdReply (1 / 2) = Finset.univ := by decide +kernel
  refine ⟨?_, by decide +kernel⟩
  simpa only [hreply] using bundledItems.thresholdReply_selected (a := 1 / 2) (by norm_num)

end ContractTheory.Extensions
