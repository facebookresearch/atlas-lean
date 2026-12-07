/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.PerfectInfoDeterminacy
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Credibility and winner regressions for perfect-information trees

* Entry against fight: (Out, Fight) and (Out, Accommodate) reach the same terminal history
  but are different complete profiles. The first is a Nash equilibrium that is not subgame
  perfect, the second is not even a Nash equilibrium, and (In, Accommodate) is the
  backward-induction outcome, hence subgame perfect and Nash.
* Tied winning moves: in a one-move win-lose tree where both moves win for player `0`, every
  strategy of player `0` is winning, two distinct ones exist, and player `1` has none.
-/

namespace PerfectInfoDeterminacyTests

open MathlibExt.GameTheory PerfectInfoGame Profile

/-! ## Entry against fight -/

private def outPay : Fin 2 → ℝ := ![1, 3]
private def fightPay : Fin 2 → ℝ := ![0, 0]
private def accPay : Fin 2 → ℝ := ![2, 1]

private def incChild : Fin (1 + 1) → PerfectInfoGame (Fin 2) :=
  ![PerfectInfoGame.leaf fightPay, PerfectInfoGame.leaf accPay]
private def incumbent : PerfectInfoGame (Fin 2) := .node 1 incChild
private def rootChild : Fin (1 + 1) → PerfectInfoGame (Fin 2) :=
  ![PerfectInfoGame.leaf outPay, incumbent]
private def entry : PerfectInfoGame (Fin 2) := .node 0 rootChild

private def incSub : ∀ k, Profile (incChild k)
  | 0 => .leaf fightPay
  | 1 => .leaf accPay

/-- The incumbent's plan: `0` fights, `1` accommodates. -/
private def reply (b : Fin 2) : Profile incumbent := .node 1 incChild b incSub

private def rootSub (b : Fin 2) : ∀ k, Profile (rootChild k)
  | 0 => .leaf outPay
  | 1 => reply b

/-- The entrant's action `a` (`0` out, `1` in) and the incumbent's planned reply `b`. -/
private def plan (a b : Fin 2) : Profile entry := .node 0 rootChild a (rootSub b)

private theorem leaf_outcome {p : Fin 2 → ℝ} (τ : Profile (.leaf p)) : τ.outcome = p := by
  cases τ
  rfl

/-- The planned reply of a complete profile, read even when the entrant stays out. -/
private def plannedReply : Profile entry → Fin 2
  | .node _ _ _ sub =>
    match sub 1 with
    | .node _ _ b _ => b

-- Same reached terminal history and payoff, different complete profiles.
example : (plan 0 0).outcome = (plan 0 1).outcome := rfl
example : plan 0 0 ≠ plan 0 1 := fun h => by
  have := congrArg plannedReply h
  exact absurd this (by decide)

private theorem reply_dev0 (τ' : Profile incumbent) (h : Deviation 0 (reply 0) τ') :
    τ'.outcome 0 = 0 := by
  unfold reply incumbent at h
  cases h
  case other _ sub' _ => exact congrFun (leaf_outcome (sub' 0)) 0

theorem outFight_isNash : (plan 0 0).IsNash := by
  intro j τ' hdev
  unfold plan entry at hdev
  fin_cases j
  · cases hdev
    case self a' sub' h =>
      fin_cases a'
      · have heq : (sub' 0).outcome 0 = 1 := congrFun (leaf_outcome (p := outPay) (sub' 0)) 0
        change (sub' 0).outcome 0 ≤ (1 : ℝ)
        rw [heq]
      · change (sub' 1).outcome 0 ≤ (1 : ℝ)
        have heq : (sub' 1).outcome 0 = 0 := reply_dev0 (sub' 1) (h 1)
        rw [heq]
        norm_num
    case other hij _ _ => exact absurd rfl hij
  · cases hdev
    case other _ sub' _ =>
      have heq : (sub' 0).outcome 1 = 3 := congrFun (leaf_outcome (p := outPay) (sub' 0)) 1
      change (sub' 0).outcome 1 ≤ (3 : ℝ)
      rw [heq]

theorem outFight_not_isSubgamePerfect : ¬ (plan 0 0).IsSubgamePerfect := by
  intro h
  have hinc : (reply 0).IsSubgamePerfect := h.sub 1
  have hdev : Deviation 1 (reply 0) (reply 1) :=
    Deviation.self incChild 0 1 incSub incSub fun k => by
      fin_cases k
      · exact Deviation.leaf _
      · exact Deviation.leaf _
  have hle := hinc.isNash 1 (reply 1) hdev
  change accPay 1 ≤ fightPay 1 at hle
  norm_num [accPay, fightPay] at hle

theorem outAccommodate_not_isNash : ¬ (plan 0 1).IsNash := by
  intro h
  have hdev : Deviation 0 (plan 0 1) (plan 1 1) :=
    Deviation.self rootChild 0 1 (rootSub 1) (rootSub 1) fun k => by
      fin_cases k
      · exact Deviation.leaf _
      · exact Deviation.other incChild (by decide) 1 incSub incSub fun k => by
          fin_cases k
          · exact Deviation.leaf _
          · exact Deviation.leaf _
  have hle := h 0 (plan 1 1) hdev
  change accPay 0 ≤ outPay 0 at hle
  norm_num [accPay, outPay] at hle

theorem inAccommodate_isBackwardInduction : (plan 1 1).IsBackwardInduction := by
  refine IsBackwardInduction.node (fun k => ?_) (fun k => ?_)
  · fin_cases k
    · change outPay 0 ≤ accPay 0
      norm_num [outPay, accPay]
    · exact le_rfl
  · fin_cases k
    · exact IsBackwardInduction.leaf _
    · refine IsBackwardInduction.node (fun k => ?_) (fun k => ?_)
      · fin_cases k
        · change fightPay 1 ≤ accPay 1
          norm_num [fightPay, accPay]
        · exact le_rfl
      · fin_cases k
        · exact IsBackwardInduction.leaf _
        · exact IsBackwardInduction.leaf _

example : (plan 1 1).IsSubgamePerfect ∧ (plan 1 1).IsNash :=
  ⟨inAccommodate_isBackwardInduction.isSubgamePerfect,
    inAccommodate_isBackwardInduction.isSubgamePerfect.isNash⟩

/-! ## Tied winning moves -/

private def win0 (i : Fin 2) : ℝ := if i = 0 then 1 else 0

private abbrev tied : PerfectInfoGame (Fin 2) := .node 0 (n := 1) fun _ => .leaf win0

private theorem tied_isAlternatingWinLose : IsAlternatingWinLose none tied :=
  IsAlternatingWinLose.node (by simp) fun _ => IsAlternatingWinLose.leaf 0 fun _ => rfl

private theorem tied_outcome (τ : Profile tied) : τ.outcome 0 = 1 := by
  cases τ with
  | node _ _ a sub => exact (congrFun (leaf_outcome (sub a)) 0).trans (by simp [win0])

theorem tied_isWinningStrategy (s : Strategy tied 0) : IsWinningStrategy tied 0 s :=
  fun σ _ => tied_outcome (assemble σ)

/-- The winning plan of player `0` that takes move `a`. -/
private def tiedPlan (a : Fin 2) : Strategy tied 0 := (a, fun _ => PUnit.unit)

example : tiedPlan 0 ≠ tiedPlan 1 ∧ IsWinningStrategy tied 0 (tiedPlan 0) ∧
    IsWinningStrategy tied 0 (tiedPlan 1) := by
  refine ⟨fun h => ?_, tied_isWinningStrategy _, tied_isWinningStrategy _⟩
  have h' : (0 : Fin 2) = 1 := congrArg Prod.fst h
  exact absurd h' (by decide)

example (s : Strategy tied 1) : ¬ IsWinningStrategy tied 1 s :=
  not_isWinningStrategy_of_ne tied_isAlternatingWinLose (by decide)
    (tied_isWinningStrategy (tiedPlan 0)) s

example : ∃! i : Fin 2, ∃ s, IsWinningStrategy tied i s :=
  existsUnique_isWinningStrategy tied tied_isAlternatingWinLose

end PerfectInfoDeterminacyTests

#print axioms MathlibExt.GameTheory.PerfectInfoGame.Profile.IsSubgamePerfect.isNash
#print axioms MathlibExt.GameTheory.PerfectInfoGame.Profile.IsSubgamePerfect.sub
#print axioms MathlibExt.GameTheory.PerfectInfoGame.eq_of_isWinningStrategy
#print axioms MathlibExt.GameTheory.PerfectInfoGame.not_isWinningStrategy_of_ne
#print axioms MathlibExt.GameTheory.PerfectInfoGame.existsUnique_isWinningStrategy
#print axioms PerfectInfoDeterminacyTests.outFight_isNash
#print axioms PerfectInfoDeterminacyTests.outFight_not_isSubgamePerfect
#print axioms PerfectInfoDeterminacyTests.outAccommodate_not_isNash
#print axioms PerfectInfoDeterminacyTests.tied_isWinningStrategy
