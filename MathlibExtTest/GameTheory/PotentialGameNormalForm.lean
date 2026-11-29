/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.PotentialGameNormalForm

import Mathlib.Tactic

open MathlibExt.GameTheory MathlibExt.GameTheory.PotentialGame

/-- Two players each pick one of two links, and a link used by `n` players has delay `n`. -/
noncomputable def twoLinks : CongestionGame (Fin 2) (Fin 2) (fun _ => Fin 2) where
  uses _ a := {a}
  delay _ n := n

theorem twoLinks_cost (i : Fin 2) (s : Fin 2 → Fin 2) :
    twoLinks.cost i s = twoLinks.load s (s i) := by
  simp [CongestionGame.cost, twoLinks]

/-- The two-link congestion game, as a strategic-form game, has a Nash equilibrium. -/
example : ∃ σ, (StrategicGame.ofCost twoLinks.cost fun _ => inferInstance).IsNash σ :=
  PotentialGame.IsExactPotential.exists_isNash (by
    rw [StrategicGame.cost_ofCost]
    exact twoLinks.isExactPotential_potential)

/-- Player `0` moving from link `0` to link `1` is a strict improvement when both players
start on link `0`, and no player improves from `![1, 0]`. -/
theorem twoLinks_isMaximalImprovementPath :
    IsMaximalImprovementPath twoLinks.cost [fun _ => 0, ![1, 0]] := by
  refine ⟨by simp, ?_, ?_⟩
  · show List.IsChain (IsStrictBetterResponse twoLinks.cost) [fun _ => 0, ![1, 0]]
    rw [List.isChain_cons_cons]
    refine ⟨⟨0, 1, ?_, ?_⟩, by simp⟩
    · funext j
      fin_cases j <;> simp [Function.update]
    · have hL1 : twoLinks.load ![1, 0] 1 = 1 := by
        show (Finset.univ.filter
          (fun i : Fin 2 => (1 : Fin 2) ∈ twoLinks.uses i (![1, 0] i))).card = 1
        rw [Finset.card_eq_one]
        exact ⟨0, by ext i; fin_cases i <;> simp [twoLinks]⟩
      have hL2 : twoLinks.load (fun _ => 0) 0 = 2 := by
        show (Finset.univ.filter
          (fun i : Fin 2 => (0 : Fin 2) ∈ twoLinks.uses i ((fun _ => 0) i))).card = 2
        have : (Finset.univ.filter
            (fun i : Fin 2 => (0 : Fin 2) ∈ twoLinks.uses i ((fun _ => 0) i))) =
            Finset.univ := by
          ext i
          simp [twoLinks]
        rw [this]
        simp
      rw [twoLinks_cost, twoLinks_cost]
      show ((twoLinks.load ![1, 0] 1 : ℕ) : ℝ) < ((twoLinks.load (fun _ => 0) 0 : ℕ) : ℝ)
      rw [hL1, hL2]
      norm_num
  · intro s' h
    change List.IsChain (IsStrictBetterResponse twoLinks.cost) ([fun _ => 0, ![1, 0]] ++ [s']) at h
    simp only [List.cons_append, List.nil_append] at h
    rw [List.isChain_cons_cons] at h
    obtain ⟨-, h2⟩ := h
    rw [List.isChain_cons_cons] at h2
    obtain ⟨⟨i, a, heq, hlt⟩, -⟩ := h2
    rw [twoLinks_cost, twoLinks_cost] at hlt
    fin_cases i <;> fin_cases a <;>
      simp [CongestionGame.load, twoLinks, heq, Function.update] at hlt
    all_goals exact absurd hlt (by decide)

/-- Matching pennies: player `0` wins on a match and player `1` on a mismatch. -/
def matchingPennies : StrategicGame (Fin 2) (fun _ => Bool) where
  payoff i σ := if (σ 0 = σ 1) = (i = 0) then 1 else -1
  strategy_nonempty _ := inferInstance

/-- Matching pennies has no Nash equilibrium, so its costs have no exact potential. -/
example : ¬ ∃ Φ, PotentialGame.IsExactPotential matchingPennies.cost Φ := by
  rintro ⟨Φ, hΦ⟩
  obtain ⟨σ, hσ⟩ := hΦ.exists_isNash
  cases h0 : σ 0 <;> cases h1 : σ 1 <;>
    simp [StrategicGame.IsNash, StrategicGame.IsBestResponse, matchingPennies, h0, h1,
      Function.update] at hσ
  all_goals norm_num at hσ

/-- The maximal path ends at a pure Nash equilibrium, through
`CongestionGame.isPureNash_of_isMaximalImprovementPath`. -/
example : PotentialGame.IsPureNash twoLinks.cost ![1, 0] :=
  twoLinks.isPureNash_of_isMaximalImprovementPath twoLinks_isMaximalImprovementPath rfl

#print axioms PotentialGame.isExactPotential_iff_root
#print axioms PotentialGame.isPureNash_iff_root
#print axioms PotentialGame.isExactPotential_cost_iff
#print axioms PotentialGame.isPureNash_cost_iff_isNash
#print axioms PotentialGame.isPureNash_iff_isNash_ofCost
#print axioms PotentialGame.IsExactPotential.exists_isNash
#print axioms PotentialGame.CongestionGame.isExactPotential_potential_root
#print axioms PotentialGame.CongestionGame.wellFounded_improvingMove
#print axioms PotentialGame.CongestionGame.isPureNash_of_isMaximalImprovementPath
#print axioms StrategicGame.isNash_of_isMaximalImprovementPath
