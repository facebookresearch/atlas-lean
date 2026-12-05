/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.LinearFisherMarketEisenbergGale

open MathlibExt.Economics Matrix

/-- One good, two buyers with budgets `1` and `3` and the same utility `1`. -/
noncomputable def tinyMarket : LinearFisherMarket (Fin 2) (Fin 1) where
  budget := ![1, 3]
  utility := fun _ _ => 1
  budget_pos := by intro i; fin_cases i <;> norm_num
  utility_nonneg := by intro i j; norm_num
  exists_valued_good := by intro i; exact ⟨0, one_pos⟩
  exists_valuing_buyer := by intro j; exact ⟨0, one_pos⟩

theorem tinyMarket_isEisenbergGaleOptimal :
    tinyMarket.IsEisenbergGaleOptimal ![![1 / 4], ![3 / 4]] := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num
  · intro j
    fin_cases j
    norm_num [Fin.sum_univ_two]
  · intro i
    fin_cases i <;> norm_num [tinyMarket, dotProduct, Fin.sum_univ_one]
  · intro y hy hypos
    obtain ⟨hnn, hle⟩ := hy
    have hsum : y 0 0 + y 1 0 ≤ 1 := by
      have h := hle 0
      rwa [Fin.sum_univ_two] at h
    have h0 : (0 : ℝ) < y 0 0 := by
      have h := hypos 0
      simpa [tinyMarket, dotProduct, Fin.sum_univ_one] using h
    have h1 : (0 : ℝ) < y 1 0 := by
      have h := hypos 1
      simpa [tinyMarket, dotProduct, Fin.sum_univ_one] using h
    have hlog : ∀ {a b : ℝ}, 0 < a → 0 < b → Real.log a - Real.log b ≤ a / b - 1 := by
      intro a b ha hb
      rw [← Real.log_div ha.ne' hb.ne']
      exact Real.log_le_sub_one_of_pos (div_pos ha hb)
    have ha := hlog h0 (by norm_num : (0 : ℝ) < 1 / 4)
    have hb := hlog h1 (by norm_num : (0 : ℝ) < 3 / 4)
    have hobj : tinyMarket.eisenbergGaleObjective y =
        Real.log (y 0 0) + 3 * Real.log (y 1 0) := by
      simp [tinyMarket, LinearFisherMarket.eisenbergGaleObjective, dotProduct,
        Fin.sum_univ_two]
    have hobjx : tinyMarket.eisenbergGaleObjective ![![1 / 4], ![3 / 4]] =
        Real.log (1 / 4 : ℝ) + 3 * Real.log (3 / 4 : ℝ) := by
      simp [tinyMarket, LinearFisherMarket.eisenbergGaleObjective, dotProduct,
        Fin.sum_univ_two]
    rw [hobj, hobjx]
    have h3 : 3 * (Real.log (y 1 0) - Real.log (3 / 4 : ℝ)) ≤ 3 * (y 1 0 / (3 / 4) - 1) :=
      by linarith
    linarith

/-- The proportional split therefore is an equilibrium allocation of the one-good market, and
satisfies the equilibrium conditions for some prices. -/
example : ∃ p : Fin 1 → ℝ, tinyMarket.IsEquilibrium p ![![1 / 4], ![3 / 4]] :=
  tinyMarket_isEisenbergGaleOptimal.exists_isEquilibrium

example : ∃ p : Fin 1 → ℝ, tinyMarket.SatisfiesEquilibriumConditions p ![![1 / 4], ![3 / 4]] :=
  tinyMarket_isEisenbergGaleOptimal.exists_satisfiesEquilibriumConditions

/-- In the one-good market the equilibrium price from the marginal rates is `4`: every buyer's
rate is `4`, so the rate bounds pin the price, and the good is fully sold. -/
example : ∃ p : Fin 1 → ℝ, p = (fun _ => (4 : ℝ)) ∧
    (∀ i j, tinyMarket.budget i * tinyMarket.utility i j /
      (tinyMarket.utility i ⬝ᵥ (![![1 / 4], ![3 / 4]] : Fin 2 → Fin 1 → ℝ) i) ≤ p j) ∧
    (∀ j, ∑ i, (![![1 / 4], ![3 / 4]] : Fin 2 → Fin 1 → ℝ) i j = 1) := by
  obtain ⟨p, -, hle, heq, hfull⟩ := tinyMarket_isEisenbergGaleOptimal.exists_price_ratio_le
  refine ⟨p, ?_, hle, hfull⟩
  funext j
  fin_cases j
  have h := heq 0 0 (by norm_num)
  norm_num [tinyMarket, dotProduct, Fin.sum_univ_one] at h
  exact h.symm

#print axioms LinearFisherMarket.IsEisenbergGaleOptimal.exists_price_ratio_le
#print axioms LinearFisherMarket.IsEisenbergGaleOptimal.exists_satisfiesEquilibriumConditions
#print axioms LinearFisherMarket.IsEisenbergGaleOptimal.exists_isEquilibrium
