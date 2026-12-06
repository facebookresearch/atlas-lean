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

/-! One consumer, two goods, endowment `(1, 1)`. `E1` has continuous, budget-exhausting demand
that is desirable at zero prices, so a strictly positive price clears both markets (it is
`(1/2, 1/2)`). `E2` has a free-disposal equilibrium at `(1, 0)` but no market-clearing price.
`E3` has budget-exhausting but discontinuous demand and no equilibrium.

The two-consumer `symmetricEconomy` has the same aggregate excess demand as `E1` on the simplex.
It tests uniqueness and rejects an incorrect price; both existence theorems apply with their
hypotheses discharged. For `E2`, only the free-disposal theorem applies. At its unique equilibrium
price `(1, 0)`, good 1 is free and in excess supply, so desirability for exact clearing fails. -/

@[expose] public section

open MathlibExt.Economics.ExchangeEquilibriumExistence

namespace MathlibExtTest.Economics.ExchangeEquilibriumExistence

/-- Test 1 economy: smooth strictly positive excess demand at zero prices. -/
def E1 : ExchangeEconomy (Fin 1) (Fin 2) where
  endowment := fun _ => ![1, 1]
  demand := fun _ p => ![1 + p 1 * (p 1 - p 0), 1 + p 0 * (p 0 - p 1)]

theorem E1_hcont : ∀ i, ContinuousOn (E1.demand i) (priceSimplex (Fin 2)) := by
  intro i
  fin_cases i
  show ContinuousOn
    (fun p : Fin 2 → ℝ => ![1 + p 1 * (p 1 - p 0), 1 + p 0 * (p 0 - p 1)]) _
  rw [continuousOn_pi]
  intro l
  fin_cases l
  · fun_prop
  · fun_prop

theorem E1_hbudget : ∀ i, ∀ p ∈ priceSimplex (Fin 2),
    ∑ l, p l * E1.demand i p l = ∑ l, p l * E1.endowment i l := by
  intro i p _
  fin_cases i
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  show p 0 * E1.demand 0 p 0 + p 1 * E1.demand 0 p 1
    = p 0 * E1.endowment 0 0 + p 1 * E1.endowment 0 1
  simp only [E1]
  simp
  ring

theorem E1_hdes : ∀ p ∈ priceSimplex (Fin 2), ∀ l, p l = 0 → 0 < E1.excessDemand p l := by
  intro p hp l hl
  obtain ⟨_, h1⟩ := hp
  have hsum : p 0 + p 1 = 1 := by
    rw [← Fin.sum_univ_two]
    exact h1
  fin_cases l
  · have hl0 : p 0 = 0 := hl
    have hz : E1.excessDemand p 0 = p 1 * (p 1 - p 0) := by
      simp [E1, ExchangeEconomy.excessDemand]
    have hp1 : p 1 = 1 := by linarith [hsum, hl0]
    show 0 < E1.excessDemand p 0
    rw [hz, hl0, hp1]
    norm_num
  · have hl1 : p 1 = 0 := hl
    have hz : E1.excessDemand p 1 = p 0 * (p 0 - p 1) := by
      simp [E1, ExchangeEconomy.excessDemand]
    have hp0 : p 0 = 1 := by linarith [hsum, hl1]
    show 0 < E1.excessDemand p 1
    rw [hz, hl1, hp0]
    norm_num

theorem E1_exists
    (hB : ∀ g : (Fin 2 → ℝ) → (Fin 2 → ℝ), ContinuousOn g (priceSimplex (Fin 2)) →
      Set.MapsTo g (priceSimplex (Fin 2)) (priceSimplex (Fin 2)) →
      ∃ p ∈ priceSimplex (Fin 2), g p = p) :
    ∃ p ∈ priceSimplex (Fin 2), (∀ l, 0 < p l) ∧ E1.excessDemand p = 0 :=
  ExchangeEconomy.exists_excessDemand_eq_zero_of_brouwer hB E1 E1_hcont E1_hbudget E1_hdes

theorem E1_clears : E1.excessDemand ![1/2, 1/2] = 0 := by
  funext l
  fin_cases l
  · show E1.excessDemand ![1/2, 1/2] 0 = (0 : Fin 2 → ℝ) 0
    simp [E1, ExchangeEconomy.excessDemand]
  · show E1.excessDemand ![1/2, 1/2] 1 = (0 : Fin 2 → ℝ) 1
    simp [E1, ExchangeEconomy.excessDemand]

/-- Test 2 economy: free disposal strictly weaker than market clearing. -/
def E2 : ExchangeEconomy (Fin 1) (Fin 2) where
  endowment := fun _ => ![1, 1]
  demand := fun _ p => ![1 + p 1, 1 - p 0]

theorem E2_equil : E2.IsFreeDisposalEquilibrium ![1, 0] := by
  constructor
  · constructor
    · intro l
      fin_cases l
      · show (0 : ℝ) ≤ (![1, 0] : Fin 2 → ℝ) 0
        simp
      · show (0 : ℝ) ≤ (![1, 0] : Fin 2 → ℝ) 1
        simp
    · show ∑ l, (![1, 0] : Fin 2 → ℝ) l = 1
      rw [Fin.sum_univ_two]
      simp
  · constructor
    · intro l
      fin_cases l
      · show E2.excessDemand ![1, 0] 0 ≤ 0
        simp [E2, ExchangeEconomy.excessDemand]
      · show E2.excessDemand ![1, 0] 1 ≤ 0
        simp [E2, ExchangeEconomy.excessDemand]
    · intro l hlt
      fin_cases l
      · show (![1, 0] : Fin 2 → ℝ) 0 = 0
        have hz : E2.excessDemand ![1, 0] 0 = 0 := by
          simp [E2, ExchangeEconomy.excessDemand]
        have hlt0 : E2.excessDemand ![1, 0] 0 < 0 := hlt
        rw [hz] at hlt0
        norm_num at hlt0
      · show (![1, 0] : Fin 2 → ℝ) 1 = 0
        simp

theorem E2_no_clear : ¬ ∃ p ∈ priceSimplex (Fin 2), E2.excessDemand p = 0 := by
  rintro ⟨p, hp, hz⟩
  obtain ⟨_, h1⟩ := hp
  have hsum : p 0 + p 1 = 1 := by
    rw [← Fin.sum_univ_two]
    exact h1
  have hz0 : E2.excessDemand p 0 = 0 := by
    have h := congrFun hz 0
    simpa using h
  have hz1 : E2.excessDemand p 1 = 0 := by
    have h := congrFun hz 1
    simpa using h
  have e0 : E2.excessDemand p 0 = p 1 := by
    simp [E2, ExchangeEconomy.excessDemand]
  have e1 : E2.excessDemand p 1 = -p 0 := by
    simp [E2, ExchangeEconomy.excessDemand]
  rw [e0] at hz0
  rw [e1] at hz1
  have hp0 : p 0 = 0 := by linarith
  linarith

/-- Test 3 economy: discontinuous demand, budget holds but no equilibrium. -/
noncomputable def E3 : ExchangeEconomy (Fin 1) (Fin 2) where
  endowment := fun _ => ![1, 1]
  demand := fun _ p =>
    letI := Classical.propDecidable (p 0 ≤ 1/2)
    if p 0 ≤ 1/2 then ![1 + p 1, 1 - p 0] else ![1 - p 1, 1 + p 0]

theorem E3_hbudget : ∀ i, ∀ p ∈ priceSimplex (Fin 2),
    ∑ l, p l * E3.demand i p l = ∑ l, p l * E3.endowment i l := by
  intro i p _
  fin_cases i
  by_cases h : p 0 ≤ 1/2
  · rw [Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [E3]
    rw [ite_eq_left h]
    simp
    ring
  · rw [Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [E3]
    rw [ite_eq_right h]
    simp
    ring

theorem E3_no_equil : ¬ ∃ p, E3.IsFreeDisposalEquilibrium p := by
  rintro ⟨p, hp, hz, _⟩
  obtain ⟨h0, h1⟩ := hp
  have hsum : p 0 + p 1 = 1 := by
    rw [← Fin.sum_univ_two]
    exact h1
  by_cases h : p 0 ≤ 1/2
  · have e0 : E3.excessDemand p 0 = p 1 := by
      simp only [E3, ExchangeEconomy.excessDemand]
      rw [ite_eq_left h]
      simp
    have hz0 := hz 0
    rw [e0] at hz0
    have hp1 : p 1 = 0 := le_antisymm hz0 (h0 1)
    have hp0 : p 0 = 1 := by linarith
    linarith
  · have e1 : E3.excessDemand p 1 = p 0 := by
      simp only [E3, ExchangeEconomy.excessDemand]
      rw [ite_eq_right h]
      simp
    have hz1 := hz 1
    rw [e1] at hz1
    have hp0 : p 0 = 0 := le_antisymm hz1 (h0 0)
    linarith

-- Unconditional market clearing for `E1` via `exists_excessDemand_eq_zero`.
example : ∃ p ∈ priceSimplex (Fin 2), (∀ l, 0 < p l) ∧ E1.excessDemand p = 0 := by
  exact ExchangeEconomy.exists_excessDemand_eq_zero E1 E1_hcont E1_hbudget E1_hdes

-- Unconditional free-disposal equilibrium for `E1` via `exists_isFreeDisposalEquilibrium`.
example : ∃ p, E1.IsFreeDisposalEquilibrium p := by
  exact ExchangeEconomy.exists_isFreeDisposalEquilibrium E1 E1_hcont E1_hbudget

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

/-! ### Free disposal in the existing one-consumer economy `E2` -/

theorem E2_hcont : ∀ i, ContinuousOn (E2.demand i) (priceSimplex (Fin 2)) := by
  intro i
  rw [continuousOn_pi]
  intro l
  fin_cases l <;> simp [E2] <;> fun_prop

theorem E2_hbudget : ∀ i, ∀ p ∈ priceSimplex (Fin 2),
    ∑ l, p l * E2.demand i p l = ∑ l, p l * E2.endowment i l := by
  intro i p _
  simp [E2, Fin.sum_univ_two]
  ring

theorem E2_demand_nonneg : ∀ i, ∀ p ∈ priceSimplex (Fin 2), ∀ l, 0 ≤ E2.demand i p l := by
  intro i p hp l
  obtain ⟨h0, h1, hs⟩ := mem_priceSimplex_two hp
  fin_cases l <;> simp [E2] <;> linarith

/-- The free-disposal equilibrium already exhibited by `E2_equil` is unique. -/
theorem E2_isFreeDisposalEquilibrium_iff (p : Fin 2 → ℝ) :
    E2.IsFreeDisposalEquilibrium p ↔ p = ![1, 0] := by
  constructor
  · rintro ⟨hp, hle, _⟩
    obtain ⟨h0, h1, hs⟩ := mem_priceSimplex_two hp
    have hz := hle 0
    have hzero : p 1 = 0 := le_antisymm (by simpa [E2, ExchangeEconomy.excessDemand] using hz) h1
    funext l
    fin_cases l <;> simp <;> linarith
  · rintro rfl
    exact E2_equil

/-- The full free-disposal existence theorem returns the independently determined price. -/
theorem E2_equilibrium_price : ∃ p, E2.IsFreeDisposalEquilibrium p ∧ p = ![1, 0] := by
  obtain ⟨p, hp⟩ := ExchangeEconomy.exists_isFreeDisposalEquilibrium E2 E2_hcont E2_hbudget
  exact ⟨p, hp, (E2_isFreeDisposalEquilibrium_iff p).mp hp⟩

/-- Good 1 has excess demand `-1` and costs zero at the unique equilibrium. -/
theorem E2_excess_supply : E2.excessDemand ![1, 0] 1 = -1 ∧ (![1, 0] : Fin 2 → ℝ) 1 = 0 := by
  simp [E2, ExchangeEconomy.excessDemand]

/-- Desirability fails for the free good, so the exact-clearing theorem does not apply. -/
theorem E2_not_desirability :
    ¬ ∀ p ∈ priceSimplex (Fin 2), ∀ l, p l = 0 → 0 < E2.excessDemand p l := by
  intro h
  have hpos := h ![1, 0] E2_equil.1 1 rfl
  rw [E2_excess_supply.1] at hpos
  norm_num at hpos

end MathlibExtTest.Economics.ExchangeEquilibriumExistence
