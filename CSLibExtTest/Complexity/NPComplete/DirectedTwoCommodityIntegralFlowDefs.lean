/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.DirectedTwoCommodityIntegralFlowDefs
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Fin

namespace MetaMathlibExt.Complexity.NPComplete.DirectedTwoCommodityIntegralFlow

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MathlibExt.Combinatorics.Graph.MaxFlowMinCutWanted

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : DirectedTwoCommodityIntegralFlowInstance) :
    directedTwoCommodityIntegralFlowDec (bitEncode i) = true ↔
      WellFormed i ∧ DirectedTwoCommodityIntegralFlowFeasible i := by
  simp [directedTwoCommodityIntegralFlowDec, bitDecode_bitEncode]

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

/-- With capacity `2` each commodity sends one unit along the arc. -/
private theorem two_feasible : DirectedTwoCommodityIntegralFlowFeasible (one 2 1 1) := by
  refine ⟨ind, ind, fun u v => ?_, flow_one 2 1 1 1 ind (fun u v => ?_) ?_,
    flow_one 2 1 1 1 ind (fun u v => ?_) ?_⟩ <;>
    first
    | (rw [cap_one]; fin_cases u <;> fin_cases v <;> decide)
    | norm_num [ind]

/-- With capacity `1` the two commodities need two units on the one arc. -/
private theorem one_infeasible : ¬ DirectedTwoCommodityIntegralFlowFeasible (one 1 1 1) := by
  rintro ⟨f₁, f₂, hsum, h₁, h₂⟩
  have a₁ := arc_ge 1 1 1 1 f₁ h₁
  have a₂ := arc_ge 1 1 1 1 f₂ h₂
  have := hsum 0 1
  rw [cap_one] at this
  simp at this
  omega

/-- `one c R₁ R₂` is well formed for positive `c`, `R₁` and `R₂`. -/
private theorem one_wellFormed (c R₁ R₂ : ℕ) (hc : 0 < c) (h₁ : 0 < R₁) (h₂ : 0 < R₂) :
    WellFormed (one c R₁ R₂) := by
  dsimp only [one, WellFormed, arcs]
  refine ⟨by simp, by simpa using hc, ⟨by decide, by decide, h₁⟩, ⟨by decide, by decide, h₂⟩⟩

/-- The decision problem accepts the encoding of `one 2 1 1`. -/
example : directedTwoCommodityIntegralFlowDec (bitEncode (one 2 1 1)) = true := by
  simp [directedTwoCommodityIntegralFlowDec, bitDecode_bitEncode,
    one_wellFormed 2 1 1 (by decide) (by decide) (by decide), two_feasible]

/-- It rejects the encoding of the well-formed instance `one 1 1 1`. -/
example : WellFormed (one 1 1 1) ∧
    directedTwoCommodityIntegralFlowDec (bitEncode (one 1 1 1)) = false :=
  ⟨one_wellFormed 1 1 1 (by decide) (by decide) (by decide), by
    simp [directedTwoCommodityIntegralFlowDec, bitDecode_bitEncode, one_infeasible]⟩

/-- `arcs` drops the capacities. -/
example : arcs ((3, [(0, 1, 4), (1, 2, 5)], (0, 2, 1), (0, 2, 1)) :
    DirectedTwoCommodityIntegralFlowInstance) = [(0, 1), (1, 2)] := rfl

/-- `capacity` reads the first record, in list order, for a repeated arc; and `0` off the
arcs. -/
example : capacity ((2, [(0, 1, 1), (0, 1, 5)], (0, 1, 1), (0, 1, 1)) :
      DirectedTwoCommodityIntegralFlowInstance) 0 1 = 1 ∧
    capacity (one 2 1 1) 1 0 = 0 := by decide

/-- Malformed: the arc `0 → 1` repeated. -/
example : ¬ WellFormed ((2, [(0, 1, 1), (0, 1, 5)], (0, 1, 1), (0, 1, 1)) :
    DirectedTwoCommodityIntegralFlowInstance) := by
  unfold WellFormed arcs; decide

/-- Malformed: the requirement `R₂ = 0`. With capacity `1` the zero flow meets it, so the
feasibility predicate alone accepts the instance. -/
example : DirectedTwoCommodityIntegralFlowFeasible (one 1 1 0) ∧ ¬ WellFormed (one 1 1 0) := by
  refine ⟨⟨ind, zero, fun u v => ?_, flow_one 1 1 0 1 ind (fun u v => ?_) ?_,
    flow_one 1 1 0 0 zero (fun u v => ?_) ?_⟩, fun h => absurd h.2.2.2.2.2 (by decide)⟩ <;>
    first
    | (rw [cap_one]; fin_cases u <;> fin_cases v <;> decide)
    | norm_num [ind, zero]

/-- Malformed: capacity `0`. -/
example : ¬ WellFormed (one 0 1 1) := fun h => absurd (h.2.1 _ (List.mem_singleton_self _))
  (by decide)

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : directedTwoCommodityIntegralFlowDec [true] = false := by
  have h : bitDecode (α := DirectedTwoCommodityIntegralFlowInstance) [true] = none := rfl
  simp [directedTwoCommodityIntegralFlowDec, h]

end MetaMathlibExt.Complexity.NPComplete.DirectedTwoCommodityIntegralFlow
