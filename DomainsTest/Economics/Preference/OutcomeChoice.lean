/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.Preference.OutcomeChoice
import Mathlib.Tactic.NormNum.Basic
import Mathlib.Tactic.FinCases

/-!
# Tests for preferences over outcomes, best responses and expected welfare

The game and the allocation problem use the same preference family `pref` on the same
allocations of two goods to the same two people.
-/

namespace MathlibExt.Economics.Preference.OutcomeChoiceTest

open Function GameTheory ExpectedUtility FairDivision.Indivisible
open MathlibExt.Economics.Preference.OutcomeChoice.Example

/-! ### Pullback -/

-- A pullback compares actions by the outcomes they reach.
example : (pref 0).comap (fun t : Fin 2 => claimOutcome ![t, 1]) |>.R 1 0 := by
  change util 0 (claimOutcome ![0, 1]) ≤ util 0 (claimOutcome ![1, 1])
  simp [util_apply, claimOutcome, val]

-- A map that identifies alternatives makes them indifferent under the pullback.
example : ((pref 1).comap fun _ : Fin 2 => allocKeep).Indiff 0 1 :=
  ⟨le_rfl, le_rfl⟩

/-! ### Week 11: one coordinate at a time -/

-- Changing one coordinate leaves the other one alone.
example : update (![0, 0] : Fin 2 → Fin 2) 1 1 0 = 0 := by decide

-- Changes of unequal coordinates commute.
example (σ : Fin 2 → Fin 2) (a b : Fin 2) :
    update (update σ 0 a) 1 b = update (update σ 1 b) 0 a :=
  update_comm (β := fun _ : Fin 2 => Fin 2) (by decide) a b σ

-- Two changes of the same coordinate need not commute: the last one wins.
example : update (update (![0, 0] : Fin 2 → Fin 2) 0 0) 0 1 ≠
    update (update (![0, 0] : Fin 2 → Fin 2) 0 1) 0 0 := by decide

-- Payoffs are coupled: person `1`'s change alters person `0`'s payoff.
example : claimGame.payoff 0 ![0, 0] = 4 ∧
    claimGame.payoff 0 (update (![0, 0] : Fin 2 → Fin 2) 1 1) = 3 := by
  constructor
  · change util 0 (claimOutcome ![0, 0]) = 4
    simp [util_apply, claimOutcome, val]
    norm_num
  · change util 0 (claimOutcome (update ![0, 0] 1 1)) = 3
    simp [util_apply, claimOutcome, val]

-- The additive aggregate of claimed-good values changes by the one coordinate difference.
example : ∑ j, val j (update (![0, 0] : Fin 2 → Fin 2) 0 1 j) = 3 := by
  rw [sum_apply_update (fun j a => val j a)]
  simp [Fin.sum_univ_two, val]
  norm_num

-- A finite change: both coordinates move.
example : ∑ j, val j ((![1, 1] : Fin 2 → Fin 2) j) - ∑ j, val j ((![0, 0] : Fin 2 → Fin 2) j) =
    -3 := by
  rw [sum_sub_sum_eq_sum_of_eqOn_compl (fun j a => val j a) Finset.univ
    (fun j hj => absurd (Finset.mem_univ j) hj)]
  simp [Fin.sum_univ_two, val]
  norm_num

/-! ### Week 12: best-response sets -/

-- Person `1`'s best replies differ as person `0`'s claim changes.
example : bestResponsesOn pref claimOutcome 1 ![0, 0] Set.univ = {1} ∧
    bestResponsesOn pref claimOutcome 1 ![1, 0] Set.univ = {0} :=
  ⟨bestResponses_one rfl, bestResponses_one rfl⟩

-- The genuine `StrategicGame.IsBestResponse`: claiming good `1` is a best reply to a claim of
-- good `0`; claiming good `0` is not.
example : claimGame.IsBestResponse 1 ![0, 0] 1 ∧ ¬ claimGame.IsBestResponse 1 ![0, 0] 0 := by
  simp only [claimGame_isBestResponse_iff, isOutcomeBestResponse_iff_mem_bestResponsesOn,
    bestResponses_one (σ := ![0, 0]) rfl, Set.mem_singleton_iff]
  decide

-- The same verdict read directly as a choice from the pulled-back preference.
example : claimGame.IsBestResponse 0 ![1, 1] 1 := by
  rw [isBestResponse_iff_mem_bestResponsesOn pref_represents (fun _ _ => rfl),
    bestResponses_zero (σ := ![1, 1]) rfl]
  rfl

-- No profile is a pure Nash equilibrium.
example : ∀ σ : Fin 2 → Fin 2, ¬ claimGame.IsNash σ := claimGame_not_isNash

-- The cost view: a best response minimizes cost.
example : ∀ t : Fin 2,
    claimGame.cost 1 (update ![0, 0] 1 1) ≤ claimGame.cost 1 (update ![0, 0] 1 t) :=
  (isBestResponse_iff_cost_le claimGame 1 ![0, 0] 1).1 <| by
    rw [claimGame_isBestResponse_iff, isOutcomeBestResponse_iff_mem_bestResponsesOn,
      bestResponses_one (σ := ![0, 0]) rfl]
    rfl

-- A game given by costs has the same best responses.
noncomputable def costGame : StrategicGame (Fin 2) (fun _ => Fin 2) :=
  StrategicGame.ofCost (fun i σ => -util i (claimOutcome σ)) fun _ => ⟨0⟩

example (i : Fin 2) (σ : Fin 2 → Fin 2) (s : Fin 2) :
    costGame.IsBestResponse i σ s ↔ claimGame.IsBestResponse i σ s := by
  rw [claimGame_isBestResponse_iff]
  refine isBestResponse_iff_isOutcomeBestResponse_of_cost (k := fun i x => -util i x)
    (fun i x y => by simpa using pref_represents i x y) (fun i σ => ?_) i σ s
  rw [costGame, StrategicGame.cost_ofCost]

example : StrategicGame.ofCost claimGame.cost claimGame.strategy_nonempty = claimGame :=
  StrategicGame.ofCost_cost claimGame

-- Finite nonempty menus have a best response; the empty menu has none.
example (σ : Fin 2 → Fin 2) (i : Fin 2) :
    (bestResponsesOn pref claimOutcome i σ {0, 1}).Nonempty :=
  bestResponsesOn_nonempty _ _ _ _ (Set.toFinite _) ⟨0, by simp⟩

example (σ : Fin 2 → Fin 2) (i : Fin 2) : bestResponsesOn pref claimOutcome i σ ∅ = ∅ := by
  ext s
  simp [bestResponsesOn, choice, PreferenceRelation.choice]

example (σ : Fin 2 → Fin 2) (i : Fin 2) : ∃ s, IsOutcomeBestResponse pref claimOutcome i σ s :=
  exists_isOutcomeBestResponse (S := fun _ : Fin 2 => Fin 2) pref claimOutcome i σ

-- A tie: when own actions do not affect the outcome, every action is a best response.
example (σ : Fin 2 → Fin 2) :
    bestResponsesOn pref (fun _ => allocKeep) 0 σ Set.univ = Set.univ := by
  ext s
  simp [bestResponsesOn, choice, PreferenceRelation.choice, pref, ofUtility]

-- Best responses depend only on the opponent's coordinate.
example : bestResponsesOn pref claimOutcome 1 ![0, 1] Set.univ =
    bestResponsesOn pref claimOutcome 1 ![0, 0] Set.univ := by
  rw [← bestResponsesOn_update_self pref claimOutcome 1 ![0, 0] 1]
  congr 1
  funext j
  fin_cases j <;> rfl

/-! ### Week 13: allocation and expected welfare -/

-- The game's outcomes are feasible exactly when the claims differ.
example : ∀ σ : Fin 2 → Fin 2,
    (∀ i, (bundle (claimOutcome σ) i).card = 1) ↔ σ 0 ≠ σ 1 := by
  decide

example : (pref 0).choice oneEach = {allocKeep} ∧ (pref 1).choice oneEach = {allocSwap} :=
  ⟨choice_oneEach.1, choice_oneEach.2.1⟩

-- Unit-weight welfare is the library's social welfare.
example : welfare (fun _ => 1) util allocKeep = socialWelfare val allocKeep :=
  welfare_one_value val allocKeep

example : socialWelfare val allocKeep = 4 ∧ socialWelfare val allocSwap = 3 := by
  obtain ⟨h1, h2⟩ := util_allocKeep
  obtain ⟨h3, h4⟩ := util_allocSwap
  unfold util at h1 h2 h3 h4
  simp only [socialWelfare, Fin.sum_univ_two, h1, h2, h3, h4]
  norm_num

-- Expected social welfare is the sum of the individual expectations.
example : expectedUtility (fun A => ∑ i, util i A) lottery = 10 / 3 := by
  rw [expectedUtility_sum, Fin.sum_univ_two, expectedUtility_util_lottery.1,
    expectedUtility_util_lottery.2]
  norm_num

-- Rescaling person `1` by `3` keeps person `1`'s comparison of the two feasible allocations.
example : (pref 1).R allocSwap allocKeep ↔
    scale 1 * util 1 allocKeep ≤ scale 1 * util 1 allocSwap :=
  (welfare_ranking_reverses.1 1).2 allocSwap allocKeep

-- The welfare ranking reverses.
example : welfare 1 util allocSwap < welfare 1 util allocKeep ∧
    welfare scale util allocKeep < welfare scale util allocSwap := by
  obtain ⟨-, -, -, h1, h2, h3, h4⟩ := welfare_ranking_reverses
  exact ⟨h1.trans h2, h3.trans h4⟩

-- Person `0`'s top outcome is infeasible.
example : allocClash ∉ oneEach ∧ util 0 allocKeep < util 0 allocClash :=
  ⟨choice_oneEach.2.2.1, choice_oneEach.2.2.2 _ (by rw [oneEach_eq]; simp)⟩

end MathlibExt.Economics.Preference.OutcomeChoiceTest
