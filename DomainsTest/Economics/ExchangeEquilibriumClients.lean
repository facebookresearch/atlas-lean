/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.ExchangeEquilibriumExistence
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
Two named exchange economies with two goods that instantiate the existing equilibrium theorems
`ExchangeEconomy.exists_isFreeDisposalEquilibrium` and `ExchangeEconomy.exists_excessDemand_eq_zero`
with every hypothesis proved.

Both economies trade along the value-neutral direction `tradeDirection p = (p 1, -p 0)`, so every
demand exhausts its budget at every price, and every demand is a polynomial in the prices, hence
continuous on the closed price simplex. Bundles stay nonnegative on the simplex, so both are pure
exchange economies.

* `symmetricEconomy`: two consumers, each endowed with one unit of each good, each buying
  `1/2 - p 0` units of the trade direction. Both theorems apply; independently, the unique
  free-disposal equilibrium is `p = (1/2, 1/2)`, where markets clear exactly.
* `satiatedEconomy`: one consumer, endowed with one unit of each good, who sells good 0 along the
  trade direction. The free-disposal theorem applies and its unique equilibrium is `p = (0, 1)`,
  where good 0 is in excess supply at price zero; no normalized price clears both markets
  exactly, and the boundary-desirability hypothesis of `exists_excessDemand_eq_zero` fails.
-/

@[expose] public section

open MathlibExt.Economics.ExchangeEquilibriumExistence

namespace DomainsTest.Economics.ExchangeEquilibriumClients

/-- Value-neutral trade direction at prices `p`: `p 1` units of good 0 against `p 0` units of
good 1. -/
def tradeDirection (p : Fin 2 → ℝ) : Fin 2 → ℝ := ![p 1, -p 0]

theorem price_dot_tradeDirection (p : Fin 2 → ℝ) : ∑ l, p l * tradeDirection p l = 0 := by
  simp only [Fin.sum_univ_two, tradeDirection, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  ring

theorem continuous_tradeDirection_apply (l : Fin 2) :
    Continuous fun p : Fin 2 → ℝ => tradeDirection p l := by
  fin_cases l
  · exact continuous_apply 1
  · exact (continuous_apply 0).neg

theorem mem_priceSimplex_two {p : Fin 2 → ℝ} (hp : p ∈ priceSimplex (Fin 2)) :
    0 ≤ p 0 ∧ 0 ≤ p 1 ∧ p 0 + p 1 = 1 := by
  obtain ⟨hnn, hsum⟩ := hp
  rw [Fin.sum_univ_two] at hsum
  exact ⟨hnn 0, hnn 1, hsum⟩

theorem mem_priceSimplex_two_iff (p : Fin 2 → ℝ) :
    p ∈ priceSimplex (Fin 2) ↔ 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ p 0 + p 1 = 1 := by
  refine ⟨mem_priceSimplex_two, fun ⟨h0, h1, hs⟩ =>
    ⟨fun l => ?_, by rw [Fin.sum_univ_two]; exact hs⟩⟩
  fin_cases l
  · exact h0
  · exact h1

/-! ### An economy with an interior equilibrium -/

/-- Two consumers, each owning one unit of each good; at prices `p` each buys `1/2 - p 0` units
of the trade direction. -/
noncomputable def symmetricEconomy : ExchangeEconomy (Fin 2) (Fin 2) where
  endowment _ _ := 1
  demand _ p l := 1 + (1 / 2 - p 0) * tradeDirection p l

theorem symmetricEconomy_continuous :
    ∀ i, ContinuousOn (symmetricEconomy.demand i) (priceSimplex (Fin 2)) := fun _ =>
  (continuous_pi fun l => continuous_const.add
    ((continuous_const.sub (continuous_apply 0)).mul
      (continuous_tradeDirection_apply l))).continuousOn

theorem symmetricEconomy_budget : ∀ i, ∀ p ∈ priceSimplex (Fin 2),
    ∑ l, p l * symmetricEconomy.demand i p l = ∑ l, p l * symmetricEconomy.endowment i l := by
  intro _ p _
  have h := price_dot_tradeDirection p
  simp only [Fin.sum_univ_two, tradeDirection, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at h ⊢
  simp only [symmetricEconomy, tradeDirection, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  linear_combination (1 / 2 - p 0) * h

theorem symmetricEconomy_demand_nonneg : ∀ i, ∀ p ∈ priceSimplex (Fin 2), ∀ l,
    0 ≤ symmetricEconomy.demand i p l := by
  intro _ p hp l
  obtain ⟨h0, h1, hs⟩ := mem_priceSimplex_two hp
  fin_cases l <;>
    simp only [symmetricEconomy, tradeDirection, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Fin.zero_eta, Fin.mk_one] <;> nlinarith

theorem symmetricEconomy_excessDemand (p : Fin 2 → ℝ) (l : Fin 2) :
    symmetricEconomy.excessDemand p l = (1 - 2 * p 0) * tradeDirection p l := by
  simp only [ExchangeEconomy.excessDemand, Finset.sum_apply, Pi.sub_apply, Fin.sum_univ_two,
    symmetricEconomy]
  ring

/-- Independent computation: the only free-disposal equilibrium of `symmetricEconomy` is
`p = (1/2, 1/2)`. -/
theorem symmetricEconomy_isFreeDisposalEquilibrium_iff (p : Fin 2 → ℝ) :
    symmetricEconomy.IsFreeDisposalEquilibrium p ↔ p = ![1 / 2, 1 / 2] := by
  constructor
  · rintro ⟨hp, hle, _⟩
    obtain ⟨h0, h1, hs⟩ := mem_priceSimplex_two hp
    have hz0 := hle 0
    have hz1 := hle 1
    rw [symmetricEconomy_excessDemand] at hz0 hz1
    simp only [tradeDirection, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at hz0 hz1
    have hhalf : p 0 = 1 / 2 := by
      rcases lt_trichotomy (p 0) (1 / 2) with hlt | heq | hgt
      · nlinarith
      · exact heq
      · nlinarith
    funext l
    fin_cases l
    · simpa using hhalf
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      linarith
  · rintro rfl
    have hz : ∀ l, symmetricEconomy.excessDemand ![1 / 2, 1 / 2] l = 0 := by
      intro l
      rw [symmetricEconomy_excessDemand]
      norm_num
    refine ⟨(mem_priceSimplex_two_iff _).mpr ⟨by norm_num, by norm_num, by norm_num⟩,
      fun l => (hz l).le, fun l hl => absurd hl (by rw [hz l]; exact lt_irrefl 0)⟩

/-- Client of the full free-disposal existence theorem, with every hypothesis discharged. -/
theorem symmetricEconomy_exists_isFreeDisposalEquilibrium :
    ∃ p, symmetricEconomy.IsFreeDisposalEquilibrium p :=
  ExchangeEconomy.exists_isFreeDisposalEquilibrium symmetricEconomy symmetricEconomy_continuous
    symmetricEconomy_budget

/-- The equilibrium produced by the existence theorem is the independently computed price
`(1/2, 1/2)`. -/
theorem symmetricEconomy_equilibrium_price :
    ∃ p, symmetricEconomy.IsFreeDisposalEquilibrium p ∧ p = ![1 / 2, 1 / 2] := by
  obtain ⟨p, hp⟩ := symmetricEconomy_exists_isFreeDisposalEquilibrium
  exact ⟨p, hp, (symmetricEconomy_isFreeDisposalEquilibrium_iff p).mp hp⟩

/-- A false price is rejected: `(1/3, 2/3)` is not a free-disposal equilibrium of
`symmetricEconomy` (good 0 is in excess demand there). -/
theorem symmetricEconomy_not_equilibrium_third :
    ¬ symmetricEconomy.IsFreeDisposalEquilibrium ![1 / 3, 2 / 3] := by
  intro h
  have h0 := congrFun ((symmetricEconomy_isFreeDisposalEquilibrium_iff _).mp h) 0
  norm_num at h0

theorem symmetricEconomy_desirability : ∀ p ∈ priceSimplex (Fin 2), ∀ l, p l = 0 →
    0 < symmetricEconomy.excessDemand p l := by
  intro p hp l hl
  obtain ⟨h0, h1, hs⟩ := mem_priceSimplex_two hp
  rw [symmetricEconomy_excessDemand]
  fin_cases l
  · simp only [Fin.zero_eta] at hl
    simp only [Fin.zero_eta, tradeDirection, Matrix.cons_val_zero]
    rw [hl]
    linarith
  · simp only [Fin.mk_one] at hl
    simp only [Fin.mk_one, tradeDirection, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have : p 0 = 1 := by linarith
    rw [this]
    norm_num

/-- Client of the full positive-price market-clearing theorem, with every hypothesis
discharged. -/
theorem symmetricEconomy_exists_clearing :
    ∃ p ∈ priceSimplex (Fin 2), (∀ l, 0 < p l) ∧ symmetricEconomy.excessDemand p = 0 :=
  ExchangeEconomy.exists_excessDemand_eq_zero symmetricEconomy symmetricEconomy_continuous
    symmetricEconomy_budget symmetricEconomy_desirability

/-! ### An economy whose equilibrium needs free disposal -/

/-- One consumer owning one unit of each good who, at prices `p`, sells one unit of the trade
direction: satiated in good 0. -/
noncomputable def satiatedEconomy : ExchangeEconomy (Fin 1) (Fin 2) where
  endowment _ _ := 1
  demand _ p l := 1 - tradeDirection p l

theorem satiatedEconomy_continuous :
    ∀ i, ContinuousOn (satiatedEconomy.demand i) (priceSimplex (Fin 2)) := fun _ =>
  (continuous_pi fun l => continuous_const.sub (continuous_tradeDirection_apply l)).continuousOn

theorem satiatedEconomy_budget : ∀ i, ∀ p ∈ priceSimplex (Fin 2),
    ∑ l, p l * satiatedEconomy.demand i p l = ∑ l, p l * satiatedEconomy.endowment i l := by
  intro _ p _
  have h := price_dot_tradeDirection p
  simp only [Fin.sum_univ_two, tradeDirection, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at h ⊢
  simp only [satiatedEconomy, tradeDirection, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  linear_combination -h

theorem satiatedEconomy_demand_nonneg : ∀ i, ∀ p ∈ priceSimplex (Fin 2), ∀ l,
    0 ≤ satiatedEconomy.demand i p l := by
  intro _ p hp l
  obtain ⟨h0, h1, hs⟩ := mem_priceSimplex_two hp
  fin_cases l <;>
    simp only [satiatedEconomy, tradeDirection, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Fin.zero_eta, Fin.mk_one] <;> linarith

theorem satiatedEconomy_excessDemand (p : Fin 2 → ℝ) (l : Fin 2) :
    satiatedEconomy.excessDemand p l = -tradeDirection p l := by
  simp only [ExchangeEconomy.excessDemand, Finset.sum_apply, Pi.sub_apply, Fin.sum_univ_one,
    satiatedEconomy]
  ring

/-- Independent computation: the only free-disposal equilibrium of `satiatedEconomy` is
`p = (0, 1)`. -/
theorem satiatedEconomy_isFreeDisposalEquilibrium_iff (p : Fin 2 → ℝ) :
    satiatedEconomy.IsFreeDisposalEquilibrium p ↔ p = ![0, 1] := by
  constructor
  · rintro ⟨hp, hle, _⟩
    obtain ⟨h0, h1, hs⟩ := mem_priceSimplex_two hp
    have hz1 := hle 1
    rw [satiatedEconomy_excessDemand] at hz1
    simp only [tradeDirection, Matrix.cons_val_one, Matrix.cons_val_fin_one, neg_neg] at hz1
    have hp0 : p 0 = 0 := le_antisymm hz1 h0
    funext l
    fin_cases l
    · simpa using hp0
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      linarith
  · rintro rfl
    refine ⟨(mem_priceSimplex_two_iff _).mpr ⟨le_rfl, zero_le_one, by norm_num⟩,
      fun l => ?_, fun l hl => ?_⟩
    · rw [satiatedEconomy_excessDemand]
      fin_cases l <;> simp [tradeDirection]
    · rw [satiatedEconomy_excessDemand] at hl
      fin_cases l
      · rfl
      · simp [tradeDirection] at hl

/-- Client of the full free-disposal existence theorem, with every hypothesis discharged; the
equilibrium it produces is the independently computed `(0, 1)`. -/
theorem satiatedEconomy_equilibrium_price :
    ∃ p, satiatedEconomy.IsFreeDisposalEquilibrium p ∧ p = ![0, 1] := by
  obtain ⟨p, hp⟩ := ExchangeEconomy.exists_isFreeDisposalEquilibrium satiatedEconomy
    satiatedEconomy_continuous satiatedEconomy_budget
  exact ⟨p, hp, (satiatedEconomy_isFreeDisposalEquilibrium_iff p).mp hp⟩

/-- At the equilibrium `(0, 1)`, good 0 is in excess supply at price zero. -/
theorem satiatedEconomy_excess_supply :
    satiatedEconomy.excessDemand ![0, 1] 0 = -1 ∧ (![0, 1] : Fin 2 → ℝ) 0 = 0 := by
  rw [satiatedEconomy_excessDemand]
  simp [tradeDirection]

/-- Free disposal is needed: no normalized price clears both markets of `satiatedEconomy`
exactly. -/
theorem satiatedEconomy_no_exact_clearing :
    ¬ ∃ p ∈ priceSimplex (Fin 2), satiatedEconomy.excessDemand p = 0 := by
  rintro ⟨p, hp, hz⟩
  obtain ⟨h0, h1, hs⟩ := mem_priceSimplex_two hp
  have hz0 := congrFun hz 0
  have hz1 := congrFun hz 1
  rw [satiatedEconomy_excessDemand] at hz0 hz1
  simp only [tradeDirection, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Pi.zero_apply, neg_neg, neg_eq_zero] at hz0 hz1
  linarith

/-- The boundary-desirability hypothesis of `exists_excessDemand_eq_zero` fails for
`satiatedEconomy`, at the price `(0, 1)` and good 0. -/
theorem satiatedEconomy_not_desirability :
    ¬ ∀ p ∈ priceSimplex (Fin 2), ∀ l, p l = 0 → 0 < satiatedEconomy.excessDemand p l := by
  intro h
  have hpos := h ![0, 1] ((mem_priceSimplex_two_iff _).mpr ⟨le_rfl, zero_le_one, by norm_num⟩)
    0 rfl
  rw [satiatedEconomy_excess_supply.1] at hpos
  norm_num at hpos

end DomainsTest.Economics.ExchangeEquilibriumClients
