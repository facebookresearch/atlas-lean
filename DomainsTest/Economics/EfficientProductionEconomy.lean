/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.EfficientProductionEconomy
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for the efficient production economy

The type of efficient production economies is inhabited for every number of goods and factors
tested here:

* with no goods and no factors, by the economy whose aggregator is zero;
* with one good and one factor, by the economy with output equal to labor input `l`, final demand
  `D(c) = c`, unit factor supply, and the selection that takes price `1`, wage `A`, no intermediate
  input and consumption `A` at each admitted technology `A`. Its selected allocations are
  competitive equilibria and maximise final demand among feasible allocations.
-/

namespace DomainsTest.Economics.EfficientProductionEconomy

open WantedExt.Economics
open scoped NNReal

/-! ### No goods and no factors -/

private def emptyPrimitives : ProductionEconomyPrimitives 0 0 where
  supply f := f.elim0
  production i := i.elim0
  demand _ := 0

private def emptyAllocation : ProductionEconomyAllocation 0 0 where
  price := 0
  wage := 0
  factor := 0
  intermediate := 0
  grossOutput := 0
  consumption := 0
  profit := 0
  aggregateOutput := 0
  domarWeight := 0

private theorem emptyEquilibrium (A : Fin 0 → ℝ) :
    CompetitiveProductionEquilibrium emptyPrimitives A emptyAllocation where
  technology_pos i := i.elim0
  production_eq i := i.elim0
  profit_eq i := i.elim0
  firm_max i := i.elim0
  budget_eq := by simp
  household_max _ _ := le_rfl
  goods_clear i := i.elim0
  factors_clear f := f.elim0
  aggregateOutput_eq := by simp [emptyAllocation, emptyPrimitives]
  domarWeight_eq i := i.elim0

example : Nonempty (efficientProductionEconomy 0 0).1 := by
  rw [(efficientProductionEconomy 0 0).2]
  exact ⟨⟨{ primitives := emptyPrimitives
            equilibrium := fun _ => emptyAllocation
            output := fun _ => 0
            steadyState := fun _ => 1 },
    fun f => f.elim0, fun i => i.elim0, fun t c => by simp [emptyPrimitives],
    fun A => emptyEquilibrium A.val, fun _ _ _ _ _ _ => le_rfl, fun _ => rfl,
    ⟨emptyAllocation, emptyEquilibrium _⟩, rfl⟩⟩

/-! ### One good and one factor -/

-- Output equals labor input, final demand is consumption, and the factor supply is one.
private def linearPrimitives : ProductionEconomyPrimitives 1 1 where
  supply _ := 1
  production _ l _ := l 0
  demand c := c 0

-- The selected allocation at technology `A`: price `1`, wage `A`, labor `1`, no intermediate
-- input, output and consumption `A`.
private noncomputable def linearAllocation (A : Fin 1 → ℝ) : ProductionEconomyAllocation 1 1 where
  price _ := 1
  wage _ := A 0
  factor _ _ := 1
  intermediate _ _ := 0
  grossOutput _ := (A 0).toNNReal
  consumption _ := (A 0).toNNReal
  profit _ := 0
  aggregateOutput := ((A 0).toNNReal : ℝ)
  domarWeight _ := 1 * ((A 0).toNNReal : ℝ) / ∑ _j : Fin 1, 1 * ((A 0).toNNReal : ℝ)

private theorem linearEquilibrium (A : Fin 1 → ℝ) (hA : 0 < A 0) :
    CompetitiveProductionEquilibrium linearPrimitives A (linearAllocation A) where
  technology_pos i := by rw [Subsingleton.elim i 0]; exact hA
  production_eq i := by
    rw [Subsingleton.elim i 0]
    simp [linearAllocation, linearPrimitives, Real.coe_toNNReal _ hA.le]
  profit_eq i := by simp [linearAllocation, Real.coe_toNNReal _ hA.le]
  firm_max i := by
    rintro ⟨l, x⟩ -
    obtain rfl : i = 0 := Subsingleton.elim i 0
    simp only [Set.mem_ofPred_eq, productionProfit, linearAllocation, linearPrimitives,
      Fin.sum_univ_one, NNReal.coe_one, NNReal.coe_zero]
    have hx : (0 : ℝ) ≤ (x 0 : ℝ) := (x 0).2
    linarith
  budget_eq := by simp [linearAllocation, linearPrimitives, Real.coe_toNNReal _ hA.le]
  household_max := by
    intro c hc
    simp only [Set.mem_ofPred_eq, linearAllocation, linearPrimitives, Fin.sum_univ_one, one_mul,
      NNReal.coe_one, mul_one, add_zero] at hc
    change c 0 ≤ (A 0).toNNReal
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hA.le, hc]
  goods_clear i := by simp [linearAllocation]
  factors_clear f := by simp [linearAllocation, linearPrimitives]
  aggregateOutput_eq := rfl
  domarWeight_eq i := rfl

-- An admitted technology vector is positive.
private theorem pos_of_mem {A : Fin 1 → ℝ} (hA : A ∈ equilibriumTechnologies linearPrimitives) :
    0 < A 0 :=
  let ⟨_, h⟩ := hA
  h.technology_pos 0

example : Nonempty (efficientProductionEconomy 1 1).1 := by
  rw [(efficientProductionEconomy 1 1).2]
  refine ⟨⟨{ primitives := linearPrimitives
             equilibrium := fun A => linearAllocation A.val
             output := fun A => (linearAllocation A.val).aggregateOutput
             steadyState := fun _ => 1 },
    fun _ => by simp [linearPrimitives], fun _ _ _ _ => rfl, fun _ _ => rfl,
    fun A => linearEquilibrium A.val (pos_of_mem A.2), ?_, fun _ => rfl,
    ⟨linearAllocation _, linearEquilibrium _ one_pos⟩, rfl⟩⟩
  intro A l x c hprod hfac
  have ha := pos_of_mem A.2
  have h1 := hprod 0
  have h2 := hfac 0
  simp only [linearPrimitives, Fin.sum_univ_one] at h1 h2
  change c 0 ≤ (A.val 0).toNNReal
  rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ ha.le]
  rw [← h2, NNReal.coe_one, mul_one, NNReal.coe_add] at h1
  have hx : (0 : ℝ) ≤ (x 0 0 : ℝ) := (x 0 0).2
  linarith

end DomainsTest.Economics.EfficientProductionEconomy
