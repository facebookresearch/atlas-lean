/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.MaximalInRange
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace MathlibExtTest.GameTheory.MechanismDesign.MaximalInRange

open MathlibExt.GameTheory.MechanismDesign
open MathlibExt.GameTheory.MechanismDesign.MaximalInRange

/-! ### A fixed range that excludes the welfare-maximizing alternative -/

private def range : Set (Fin 3) := {a | a = 0 ∨ a = 1}

private def first : range := ⟨0, Or.inl rfl⟩

private def second : range := ⟨1, Or.inr rfl⟩

local instance : DecidablePred (· ∈ range) := fun a ↦ inferInstanceAs (Decidable (a = 0 ∨ a = 1))

local instance : Nonempty range := ⟨first⟩

private noncomputable def rule (v : Fin 2 → Fin 3 → ℝ) : range :=
  if VCG.welfare v (0 : Fin 3) ≤ VCG.welfare v (1 : Fin 3) then second else first

private theorem rule_mir : IsMaximalInRange range rule := by
  intro v a
  rcases a.property with ha | ha
  · have he : a = first := Subtype.ext ha
    subst a
    unfold rule
    split
    · assumption
    · exact le_rfl
  · have he : a = second := Subtype.ext ha
    subst a
    unfold rule
    split
    · exact le_rfl
    · exact le_of_lt (lt_of_not_ge (by assumption))

-- Agent 0 values outcome 0 at 4; agent 1 values outcome 1 at 3; outcome 2 is worth 100 to
-- both but is outside the range.
private def truth (i : Fin 2) (a : Fin 3) : ℝ :=
  if a = 2 then 100 else if i = 0 then (if a = 0 then 4 else 0) else (if a = 1 then 3 else 0)

private theorem welfare_truth :
    VCG.welfare truth 0 = 4 ∧ VCG.welfare truth 1 = 3 ∧ VCG.welfare truth 2 = 200 := by
  norm_num [VCG.welfare, truth, Fin.sum_univ_two]

-- The rule picks outcome 0, not the out-of-range outcome 2.
private theorem rule_truth : (rule truth : Fin 3) = 0 := by
  obtain ⟨h0, h1, -⟩ := welfare_truth
  simp only [rule, h0, h1]
  norm_num [first]

-- Agent 1 overstates outcome 1 at 10; the outcome switches to 1.
private def lie : Fin 3 → ℝ := fun a ↦ if a = 1 then 10 else 0

private theorem rule_lie : (rule (Function.update truth 1 lie) : Fin 3) = 1 := by
  have h0 : VCG.welfare (Function.update truth 1 lie) 0 = 4 := by
    norm_num [VCG.welfare, truth, lie, Fin.sum_univ_two, Function.update]
  have h1 : VCG.welfare (Function.update truth 1 lie) 1 = 10 := by
    norm_num [VCG.welfare, truth, lie, Fin.sum_univ_two, Function.update]
  simp only [rule, h0, h1]
  norm_num [second]

-- The deviation outcome is in the fixed range, so its true welfare 3 is at most 4.
example : VCG.welfare truth (rule (Function.update truth 1 lie) : Fin 3) ≤
    VCG.welfare truth (rule truth : Fin 3) := rule_mir.welfare_le _ _

-- The truthful outcome does not maximize true welfare over all alternatives.
example : VCG.welfare truth (rule truth : Fin 3) < VCG.welfare truth 2 := by
  rw [rule_truth, welfare_truth.1, welfare_truth.2.2]
  norm_num

-- Range feasibility: every chosen outcome avoids outcome 2.
example (v : Fin 2 → Fin 3 → ℝ) : (rule v : Fin 3) ∈ ({a | a ≠ 2} : Set (Fin 3)) :=
  mem_of_subset (fun a ha ↦ by rcases ha with rfl | rfl <;> decide) rule v

example : range.Nonempty := range_nonempty rule

-- The general theorem gives incentive compatibility with range Clarke payments.
example : VCG.IsIncentiveCompatible (fun u ↦ (rule u : Fin 3))
    (VCG.grovesPayment (fun u ↦ (rule u : Fin 3)) (rangeClarkePivot range)) :=
  rule_mir.isIncentiveCompatible (rangeClarkePivot_independent range)

example : IsDominantStrategyIncentiveCompatible
    (Taxation.quasilinearUtility (V := fun _ : Fin 2 ↦ Fin 3 → ℝ) (fun _ θ ↦ θ))
    (fun b ↦ ((rule b : Fin 3),
      VCG.grovesPayment (fun u ↦ (rule u : Fin 3)) (rangeClarkePivot range) b)) :=
  rule_mir.isDominantStrategyIncentiveCompatible (rangeClarkePivot_independent range)

-- Plugs directly into the taxation principle without any wrapper conversion.
example : Taxation.HasTaxationMenus (V := fun _ : Fin 2 ↦ Fin 3 → ℝ) (fun _ θ ↦ θ)
    (fun u ↦ (rule u : Fin 3))
    (VCG.grovesPayment (fun u ↦ (rule u : Fin 3)) (rangeClarkePivot range)) :=
  Taxation.taxationPrinciple_iff.mp
    (rule_mir.isDominantStrategyIncentiveCompatible (rangeClarkePivot_independent range))

example : AffineMaximizer.IsAffineMaximizer rule := rule_mir.isAffineMaximizer

-- Agent 1's utilities: truth gives 0 - 0 = 0 at price 0; the lie gives 3 - 4 = -1.
private theorem range_univ :
    (Finset.univ : Finset range) = {first, second} := by
  ext a
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  rcases a.property with ha | ha
  · exact Or.inl (Subtype.ext ha : a = first)
  · exact Or.inr (Subtype.ext ha : a = second)

private theorem pivot_eq (v : Fin 2 → Fin 3 → ℝ) :
    rangeClarkePivot range 1 v = max (VCG.othersWelfare v 1 0) (VCG.othersWelfare v 1 1) := by
  unfold rangeClarkePivot VCG.clarkePivot
  rw [Finset.sup'_congr (Finset.univ_nonempty) range_univ (fun _ _ ↦ rfl)]
  simp [first, second, restrictProfile, VCG.othersWelfare]

private theorem others_truth :
    VCG.othersWelfare truth 1 0 = 4 ∧ VCG.othersWelfare truth 1 1 = 0 := by
  have he : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  simp [VCG.othersWelfare, he, truth]

example : Taxation.quasilinearUtility (V := fun _ : Fin 2 ↦ Fin 3 → ℝ) (fun _ θ ↦ θ) 1 (truth 1)
    ((rule truth : Fin 3),
      VCG.grovesPayment (fun u ↦ (rule u : Fin 3)) (rangeClarkePivot range) truth) = 0 := by
  simp only [Taxation.quasilinearUtility, VCG.grovesPayment, pivot_eq, others_truth.1,
    others_truth.2, rule_truth]
  norm_num [truth]

example : Taxation.quasilinearUtility (V := fun _ : Fin 2 ↦ Fin 3 → ℝ) (fun _ θ ↦ θ) 1 (truth 1)
    ((rule (Function.update truth 1 lie) : Fin 3),
      VCG.grovesPayment (fun u ↦ (rule u : Fin 3)) (rangeClarkePivot range)
        (Function.update truth 1 lie)) = -1 := by
  have hp : ∀ a, VCG.othersWelfare (Function.update truth 1 lie) 1 a =
      VCG.othersWelfare truth 1 a := VCG.othersWelfare_update truth 1 lie
  simp only [Taxation.quasilinearUtility, VCG.grovesPayment, pivot_eq, hp, others_truth.1,
    others_truth.2, rule_lie]
  norm_num [truth]

/-! ### Report-dependent singleton menus -/

example : singletonMenuRule highTrue = false := singletonMenuRule_truth

example : singletonMenuRule (Function.update highTrue () fun _ ↦ 0) = true :=
  singletonMenuRule_lie

-- The lie's outcome is not on the truthful menu: the menu moved with the report.
example : true ∉ singletonMenu highTrue := by
  simp [singletonMenu, singletonMenuRule_truth]

-- The true valuation is held fixed: after the lie, the agent still values `true` at 1.
example : highTrue () (singletonMenuRule (Function.update highTrue () fun _ ↦ 0)) = 1 := by
  rw [singletonMenuRule_lie]
  norm_num [highTrue]

example : VCG.IndependentOfOwn (fun (_ : Unit) (_ : Unit → Bool → ℝ) ↦ (0 : ℝ)) :=
  fun _ _ _ ↦ rfl

example : IsMaximalInMenu singletonMenu singletonMenuRule := singletonMenuRule_isMaximalInMenu

example : ¬ VCG.IsIncentiveCompatible singletonMenuRule
    (VCG.grovesPayment singletonMenuRule (fun _ _ ↦ 0)) :=
  singletonMenuRule_not_isIncentiveCompatible

-- The union of all menus is `{false, true}`; the rule is not maximal in that fixed range.
example (f : (Unit → Bool → ℝ) → (Set.univ : Set Bool))
    (hf : ∀ v, (f v : Bool) = singletonMenuRule v) : ¬ IsMaximalInRange Set.univ f :=
  singletonMenuRule_not_isMaximalInRange f hf

-- A constant menu recovers the fixed-range theorem.
example (f : (Fin 2 → Fin 3 → ℝ) → Fin 3) (hf : IsMaximalInMenu (fun _ ↦ range) f) :
    VCG.IsIncentiveCompatible f (VCG.grovesPayment f (rangeClarkePivot range)) :=
  hf.isMaximalInRange.isIncentiveCompatible (rangeClarkePivot_independent range)

end MathlibExtTest.GameTheory.MechanismDesign.MaximalInRange
