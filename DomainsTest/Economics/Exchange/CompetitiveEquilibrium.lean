/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.Consumer.LocalNonsatiation
import Domains.Economics.Exchange.CompetitiveEquilibrium
import Mathlib.Data.Fin.Tuple.Reflection
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace MathlibExt.Economics.ExchangeEconomy

open Matrix
open scoped BigOperators

private def twoGoods : ExchangeEconomy Unit (Fin 2) where
  endowment _ := ![2, 9]
  utility _ x := x 0

private def flat : ExchangeEconomy Unit (Fin 2) where
  endowment _ := ![2, 9]
  utility _ _ := 0

private noncomputable def stepUtility : ExchangeEconomy Unit (Fin 2) where
  endowment := twoGoods.endowment
  utility _ x := if x 0 ≤ 1 then 0 else x 0

private def negativeEndowment : ExchangeEconomy (Fin 2) (Fin 1) where
  endowment i := if i = 0 then ![-1] else ![2]
  utility _ _ := 0

private def price : Fin 2 → ℝ := ![1, 0]

private def allocation : Unit → Fin 2 → ℝ := fun _ ↦ ![2, 0]

private theorem price_value (x : Fin 2 → ℝ) : price ⬝ᵥ x = x 0 := by
  norm_num [dotProduct, Fin.sum_univ_two, price]

private theorem chosenDemand (i : Unit) : allocation i ∈ twoGoods.demandSet i price := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro l
    fin_cases l <;> norm_num [allocation]
  · rw [price_value, price_value]
    norm_num [allocation, twoGoods]
  · intro y hy
    have hb := hy.2
    rw [price_value, price_value] at hb
    simpa [twoGoods, allocation] using hb

private theorem endowmentNonneg (i : Unit) : 0 ≤ twoGoods.endowment i := by
  intro l
  fin_cases l <;> norm_num [twoGoods]

private theorem clearing : twoGoods.IsCompetitiveEquilibrium price allocation := by
  refine ⟨endowmentNonneg, ?_, chosenDemand, fun l ↦ ?_⟩
  · intro l
    fin_cases l <;> norm_num [price]
  · fin_cases l <;> norm_num [allocationExcess_apply, allocation, twoGoods, price]

example : twoGoods.allocationExcess allocation 1 = -9 := by
  norm_num [allocationExcess_apply, twoGoods, allocation]

example : twoGoods.allocationExcess allocation 0 = 0 :=
  twoGoods.allocationExcess_eq_zero_of_price_pos clearing (by norm_num [price])

example : twoGoods.IsWalrasianEquilibrium price allocation := by
  refine (twoGoods.isCompetitiveEquilibrium_iff_isWalrasianEquilibrium endowmentNonneg ?_).1
    clearing
  intro h
  have := congrFun h (0 : Fin 2)
  norm_num [price] at this

-- A zero price does not allow aggregate demand to exceed the endowment.
example : ¬ twoGoods.IsCompetitiveEquilibrium price (fun _ ↦ ![2, 10]) := by
  intro h
  have hg := (h.2.2.2 (1 : Fin 2)).1
  norm_num [allocationExcess_apply, twoGoods] at hg

-- Strictly preferred but unaffordable, and affordable but strictly worse.
example : (![3, 0] : Fin 2 → ℝ) ∉ twoGoods.demandSet () price := by
  intro h
  have hb := h.1.2
  rw [price_value, price_value] at hb
  norm_num [twoGoods] at hb

example : (![1, 0] : Fin 2 → ℝ) ∉ twoGoods.demandSet () price := by
  intro h
  have hv := h.2 (allocation ()) (chosenDemand ()).1
  norm_num [twoGoods, allocation] at hv

-- Satiation does not force an agent to spend their whole budget.
example : 0 ∈ flat.demandSet () price := by
  refine ⟨⟨(show (0 : Fin 2 → ℝ) ≤ 0 from le_rfl), ?_⟩, fun _ _ ↦ le_rfl⟩
  rw [price_value, price_value]
  norm_num [flat]

-- A flat utility and zero prices allow free disposal, but the existing
-- Walrasian predicate excludes the zero price vector.
example : flat.IsCompetitiveEquilibrium 0 0 ∧ ¬ flat.IsWalrasianEquilibrium 0 0 := by
  refine ⟨⟨?_, le_rfl, ?_, ?_⟩, fun h ↦ h.2.1 rfl⟩
  · intro i l
    fin_cases l <;> norm_num [flat]
  · intro i
    refine ⟨⟨(show (0 : Fin 2 → ℝ) ≤ 0 from le_rfl), ?_⟩, fun _ _ ↦ le_rfl⟩
    simp [dotProduct]
  · intro l
    fin_cases l <;> norm_num [allocationExcess_apply, flat]

example : Consumer.LocallyNonsatiated (twoGoods.utility ()) {x | 0 ≤ x} := by
  intro x hx ε hε
  refine ⟨x + Pi.single 0 (ε / 2), ?_, ?_, ?_⟩
  · intro l
    have hn : (0 : ℝ) ≤ Pi.single (M := fun _ ↦ ℝ) (0 : Fin 2) (ε / 2) l := by
      by_cases h : l = 0
      · subst h
        simp
        linarith
      · simp [h]
    exact add_nonneg (hx l) hn
  · rw [dist_pi_lt_iff hε]
    intro l
    by_cases h : l = 0
    · subst h
      simp [Real.dist_eq, abs_of_pos (half_pos hε)]
      linarith
    · simp [h, hε]
  · simp [twoGoods]
    linarith

example : ¬ Consumer.LocallyNonsatiated (flat.utility ()) {x | 0 ≤ x} := by
  intro h
  obtain ⟨_, _, _, hbetter⟩ := h 0 (show (0 : Fin 2 → ℝ) ≤ 0 from le_rfl) 1 one_pos
  exact lt_irrefl _ hbetter

-- Having a better bundle somewhere is weaker than improving in every neighborhood.
example : stepUtility.utility () 0 < stepUtility.utility () ![2, 0] := by
  norm_num [stepUtility]

example : ¬ Consumer.LocallyNonsatiated (stepUtility.utility ()) {x | 0 ≤ x} := by
  intro h
  obtain ⟨y, _, hdist, hu⟩ := h 0 (show (0 : Fin 2 → ℝ) ≤ 0 from le_rfl) (1 / 2) (by norm_num)
  have hclose := (dist_le_pi_dist y (0 : Fin 2 → ℝ) 0).trans_lt hdist
  change dist (y 0) 0 < 1 / 2 at hclose
  rw [Real.dist_eq, sub_zero] at hclose
  have hle : y 0 ≤ 1 := (le_abs_self _).trans (hclose.le.trans (by norm_num))
  simp [stepUtility, hle] at hu

-- Aggregate supply alone does not ensure nonnegative individual endowments.
example (p : Fin 1 → ℝ) (x : Fin 2 → Fin 1 → ℝ) :
    ¬ negativeEndowment.IsCompetitiveEquilibrium p x := by
  intro h
  have hn := h.1 0 0
  norm_num [negativeEndowment] at hn

end MathlibExt.Economics.ExchangeEconomy
