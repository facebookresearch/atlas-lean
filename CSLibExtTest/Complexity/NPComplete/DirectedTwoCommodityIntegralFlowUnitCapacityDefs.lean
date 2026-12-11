/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.DirectedTwoCommodityIntegralFlowUnitCapacityDefs
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Fin

namespace MetaMathlibExt.Complexity.NPComplete.DirectedTwoCommodityIntegralFlowUnitCapacity

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.DirectedTwoCommodityIntegralFlow

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : DirectedTwoCommodityIntegralFlowInstance) :
    unitCapacityDec (bitEncode i) = true ↔
      UnitWellFormed i ∧ DirectedTwoCommodityIntegralFlowFeasible i := by
  simp [unitCapacityDec, bitDecode_bitEncode]

/-- One arc `0 → 1` of capacity `c` and the commodities `(0, 1, R₁)` and `(0, 1, R₂)`. -/
private abbrev one (c R₁ R₂ : ℕ) : DirectedTwoCommodityIntegralFlowInstance :=
  (2, [(0, 1, c)], (0, 1, R₁), (0, 1, R₂))

/-- The capacity of `one c R₁ R₂` is `c` on the arc `0 → 1` and `0` elsewhere. -/
private theorem cap_one (c R₁ R₂ : ℕ) (u v : Fin 2) :
    capacity (one c R₁ R₂) u v = if (u : ℕ) = 0 ∧ (v : ℕ) = 1 then c else 0 := by
  fin_cases u <;> fin_cases v <;> simp [capacity]

/-- One unit on the arc `0 → 1`. -/
private def ind (u v : Fin 2) : ℕ := if (u : ℕ) = 0 ∧ (v : ℕ) = 1 then 1 else 0

/-- No flow at all. -/
private def zero (_ _ : Fin 2) : ℕ := 0

/-- A flow `f` on `one c R₁ R₂` that stays within the capacity is a flow for any requirement
`R` up to its net inflow at `1`. -/
private theorem flow_one (c R₁ R₂ R : ℕ) (f : Fin 2 → Fin 2 → ℕ)
    (hf : ∀ u v, f u v ≤ capacity (one c R₁ R₂) u v)
    (hR : (R : ℝ) ≤ (f 0 1 + f 1 1 : ℝ) - (f 1 0 + f 1 1 : ℝ)) :
    CommodityFlow (one c R₁ R₂) (0, 1, R) f := by
  refine ⟨show (0 : ℕ) < 2 by decide, show (1 : ℕ) < 2 by decide, ⟨fun u v => by positivity,
    fun u v => show (f u v : ℝ) ≤ capacity (one c R₁ R₂) u v by exact_mod_cast hf u v,
    fun v hs ht => ?_⟩, ?_⟩
  · exfalso
    fin_cases v
    · exact hs rfl
    · exact ht rfl
  · rw [Fin.sum_univ_two, Fin.sum_univ_two]
    exact hR

/-- On `one c R₁ R₂` a commodity flow of requirement `R` puts at least `R` on the arc `0 → 1`. -/
private theorem arc_ge (c R₁ R₂ R : ℕ) (f : Fin 2 → Fin 2 → ℕ)
    (h : CommodityFlow (one c R₁ R₂) (0, 1, R) f) : R ≤ f 0 1 := by
  obtain ⟨hs, ht, hfeas, hR⟩ := h
  rw [Fin.sum_univ_two, Fin.sum_univ_two] at hR
  have h0 : (0 : ℝ) ≤ f 1 0 := by positivity
  have : (R : ℝ) ≤ f 0 1 := by
    change (R : ℝ) ≤ (f 0 1 + f 1 1 : ℝ) - (f 1 0 + f 1 1 : ℝ) at hR
    linarith
  exact_mod_cast this

/-- Unit arcs `0 → 1` and `1 → 0`; commodity `1` from `0` to `1`, commodity `2` back. -/
private abbrev both : DirectedTwoCommodityIntegralFlowInstance :=
  (2, [(0, 1, 1), (1, 0, 1)], (0, 1, 1), (1, 0, 1))

/-- The capacity of `both` is `1` between distinct vertices. -/
private theorem cap_both (u v : Fin 2) : capacity both u v = if u ≠ v then 1 else 0 := by
  fin_cases u <;> fin_cases v <;> decide

/-- One unit on the arc `1 → 0`. -/
private def back (u v : Fin 2) : ℕ := if (u : ℕ) = 1 ∧ (v : ℕ) = 0 then 1 else 0

/-- Each commodity uses its own arc. -/
private theorem both_feasible : DirectedTwoCommodityIntegralFlowFeasible both := by
  refine ⟨ind, back, fun u v => ?_,
    ⟨show (0 : ℕ) < 2 by decide, show (1 : ℕ) < 2 by decide,
      ⟨fun u v => by positivity, fun u v => ?_, fun v hs ht => ?_⟩, ?_⟩,
    ⟨show (1 : ℕ) < 2 by decide, show (0 : ℕ) < 2 by decide,
      ⟨fun u v => by positivity, fun u v => ?_, fun v hs ht => ?_⟩, ?_⟩⟩
  all_goals first
    | (rw [cap_both]; fin_cases u <;> fin_cases v <;> decide)
    | (have := cap_both u v
       fin_cases u <;> fin_cases v <;> simp_all [ind, back])
    | (exfalso; fin_cases v <;> simp_all)
    | (rw [Fin.sum_univ_two, Fin.sum_univ_two]; norm_num [ind, back])

/-- `both` is unit well formed. -/
private theorem both_wellFormed : UnitWellFormed both :=
  ⟨by unfold WellFormed arcs; decide, by decide, rfl⟩

/-- The unit instance `one 1 1 1` is unit well formed. -/
private theorem one_wellFormed : UnitWellFormed (one 1 1 1) :=
  ⟨by unfold WellFormed arcs; decide, by decide, rfl⟩

/-- With one unit arc the two commodities need two units on it. -/
private theorem one_infeasible : ¬ DirectedTwoCommodityIntegralFlowFeasible (one 1 1 1) := by
  rintro ⟨f₁, f₂, hsum, h₁, h₂⟩
  have a₁ := arc_ge 1 1 1 1 f₁ h₁
  have a₂ := arc_ge 1 1 1 1 f₂ h₂
  have := hsum 0 1
  rw [cap_one] at this
  simp at this
  omega

/-- The decision problem accepts the encoding of `both`. -/
example : unitCapacityDec (bitEncode both) = true := by
  simp [unitCapacityDec, bitDecode_bitEncode, both_wellFormed, both_feasible]

/-- It rejects the encoding of the unit well-formed instance `one 1 1 1`. -/
example : unitCapacityDec (bitEncode (one 1 1 1)) = false := by
  simp [unitCapacityDec, bitDecode_bitEncode, one_infeasible]

/-- The restriction: capacity `2` is a well-formed and feasible two-commodity instance that
the unit-capacity problem rejects. -/
example : WellFormed (one 2 1 1) ∧ DirectedTwoCommodityIntegralFlowFeasible (one 2 1 1) ∧
    unitCapacityDec (bitEncode (one 2 1 1)) = false := by
  have hf : DirectedTwoCommodityIntegralFlowFeasible (one 2 1 1) := by
    refine ⟨ind, ind, fun u v => ?_, flow_one 2 1 1 1 ind (fun u v => ?_) (by norm_num [ind]),
      flow_one 2 1 1 1 ind (fun u v => ?_) (by norm_num [ind])⟩ <;>
      (rw [cap_one]; fin_cases u <;> fin_cases v <;> decide)
  have hu : ¬ UnitWellFormed (one 2 1 1) := fun h =>
    absurd (h.2.1 _ (List.mem_singleton_self _)) (by decide)
  exact ⟨by unfold WellFormed arcs; decide, hf,
    by simp [unitCapacityDec, bitDecode_bitEncode, hu]⟩

/-- The restriction: the requirement `R₁ = 2` is not unit, while `R₂ = 2` is allowed. -/
example : ¬ UnitWellFormed (one 1 2 1) ∧ UnitWellFormed (one 1 1 2) :=
  ⟨fun h => absurd h.2.2 (by decide), ⟨by unfold WellFormed arcs; decide, by decide, rfl⟩⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : unitCapacityDec [true] = false := by
  have h : bitDecode (α := DirectedTwoCommodityIntegralFlowInstance) [true] = none := rfl
  simp [unitCapacityDec, h]

end MetaMathlibExt.Complexity.NPComplete.DirectedTwoCommodityIntegralFlowUnitCapacity
