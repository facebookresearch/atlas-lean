/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import MathlibExt.GameTheory.FairDivision.Indivisible
public import MathlibExt.GameTheory.FairDivision.MaxNashWelfare
public import MathlibExt.GameTheory.FairDivision.MaxNashWelfareSource

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace MathlibExtTest.GameTheory.FairDivision.MaxNashWelfareSource

@[expose] public section

open MathlibExt.GameTheory.FairDivision.Indivisible

/-! ### T1: the different-stage counterexample (two agents, one good, values `1, 2`) -/

/-- The counterexample weights are nonnegative. -/
theorem twoStageGap_nonneg : ∀ i g, 0 ≤ twoStageGapVal i g := by
  intro i g
  unfold twoStageGapVal
  split_ifs <;> norm_num

/-- T1a: the low-value owner is a legitimate source outcome but not a global maximizer. -/
theorem t1_source_not_global :
    IsSourceMaxNashWelfare twoStageGapVal twoStageGapAlloc ∧
      ¬ IsMaxNashWelfare twoStageGapVal twoStageGapAlloc :=
  ⟨⟨_, twoStageGap_isSourceMaxNashWelfareFor⟩, twoStageGap_not_isMaxNashWelfare⟩

/-- T1b: the other tie choice `S = {1}` selects the high-value owner. Both stage-1 choices
are legitimate, and the source theorem covers both. -/
theorem t1_rival_isSource :
    IsSourceMaxNashWelfareFor twoStageGapVal {1} twoStageGapRival := by
  obtain ⟨-, -, -, r1⟩ := twoStageGap_values
  refine ⟨⟨⟨twoStageGapRival, fun i hi => ?_⟩, fun T hT => ?_⟩, fun g => ?_, fun B hB => ?_⟩
  · rw [Finset.mem_singleton.mp hi, r1]
    norm_num
  · simpa using hT.card_le
  · exact Finset.mem_singleton_self 1
  · have hBR : B = twoStageGapRival := funext fun g => Finset.mem_singleton.mp (hB g)
    rw [hBR]

/-- T1c: the source outcome is EF1 and Pareto optimal by the general source theorem. -/
theorem t1_isEF1_isParetoOptimal :
    IsEF1 twoStageGapVal twoStageGapAlloc ∧ IsParetoOptimal twoStageGapVal twoStageGapAlloc :=
  ⟨twoStageGap_isSourceMaxNashWelfareFor.isEF1 twoStageGap_nonneg,
    twoStageGap_isSourceMaxNashWelfareFor.isParetoOptimal twoStageGap_nonneg⟩

/-- T1d: the outsider envies the holder (EF fails), so EF1 needs the removal of the good. -/
theorem t1_not_isEF : ¬ IsEF twoStageGapVal twoStageGapAlloc := by
  intro h
  have hb : bundle twoStageGapAlloc 0 = Finset.univ := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have := h 1 0
  obtain ⟨-, h1, -, -⟩ := twoStageGap_values
  rw [h1, hb] at this
  norm_num [bundleValue, twoStageGapVal, h10] at this

/-! ### T2: the rescaling bridge on the counterexample -/

/-- Scaled values for `scaleOn {0} K`: agent `0`'s weight becomes `K`, agent `1` keeps `2`. -/
theorem t2_scaled_values (K : ℝ) :
    value (scaleOn {0} K twoStageGapVal) twoStageGapAlloc 0 = K ∧
      value (scaleOn {0} K twoStageGapVal) twoStageGapAlloc 1 = 0 ∧
        value (scaleOn {0} K twoStageGapVal) twoStageGapRival 0 = 0 ∧
          value (scaleOn {0} K twoStageGapVal) twoStageGapRival 1 = 2 := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have ha0 : bundle twoStageGapAlloc 0 = Finset.univ := by decide
  have ha1 : bundle twoStageGapAlloc 1 = ∅ := by decide
  have hr0 : bundle twoStageGapRival 0 = ∅ := by decide
  have hr1 : bundle twoStageGapRival 1 = Finset.univ := by decide
  simp [value, bundleValue, ha0, ha1, hr0, hr1, scaleOn, twoStageGapVal, h10]

/-- Every allocation of one good to two agents is one of the two named ones. -/
theorem t2_allocation_cases (B : Fin 1 → Fin 2) :
    B = twoStageGapAlloc ∨ B = twoStageGapRival := by
  have hB : B = fun _ => B 0 := funext fun g => by rw [Subsingleton.elim g 0]
  rcases Fin.exists_fin_two.mp ⟨B 0, rfl⟩ with h | h
  · left
    rw [hB, h]
    rfl
  · right
    rw [hB, h]
    rfl

/-- T2a: with factor `K = 3` on `S = {0}`, the source outcome is a global maximizer. -/
theorem t2_scaled_isMaxNashWelfare :
    IsMaxNashWelfare (scaleOn {0} 3 twoStageGapVal) twoStageGapAlloc := by
  obtain ⟨a0, a1, r0, r1⟩ := t2_scaled_values 3
  have hA : positiveAgents (scaleOn {0} 3 twoStageGapVal) twoStageGapAlloc = {0} := by
    ext i
    rw [mem_positiveAgents, Finset.mem_singleton]
    fin_cases i <;> simp [a0, a1]
  have hR : positiveAgents (scaleOn {0} 3 twoStageGapVal) twoStageGapRival = {1} := by
    ext i
    rw [mem_positiveAgents, Finset.mem_singleton]
    fin_cases i <;> simp [r0, r1]
  intro B
  rcases t2_allocation_cases B with rfl | rfl
  · exact ⟨le_rfl, fun _ => le_rfl⟩
  · refine ⟨by rw [hA, hR]; rfl, fun _ => ?_⟩
    simp only [positiveWelfare, hA, hR, Finset.prod_singleton, a0, r1]
    norm_num

/-- T2b (failing control): with `K = 1` the rescaling is the identity and the source
outcome is not a global maximizer, so the factor is essential. -/
theorem t2_unit_scale_fails :
    ¬ IsMaxNashWelfare (scaleOn {0} 1 twoStageGapVal) twoStageGapAlloc := by
  have h : scaleOn {0} 1 twoStageGapVal = twoStageGapVal := by
    funext i g
    simp [scaleOn]
  rw [h]
  exact twoStageGap_not_isMaxNashWelfare

/-! ### T3: a global maximizer that is not a source outcome -/

/-- Agent `0` values good `0` at `1`; every other weight is zero. -/
def outsiderVal : Fin 2 → Fin 2 → ℝ := fun i g => if i = 0 ∧ g = 0 then 1 else 0

/-- Good `g` goes to agent `g`: the worthless good `1` sits with the outsider `1`. -/
def outsiderAlloc : Fin 2 → Fin 2 := fun g => g

/-- The weights of `outsiderVal` are nonnegative. -/
theorem outsiderVal_nonneg : ∀ i g, 0 ≤ outsiderVal i g := by
  intro i g
  unfold outsiderVal
  split_ifs <;> norm_num

/-- Agent `1` has value zero under every allocation. -/
theorem outsider_value_one (B : Fin 2 → Fin 2) : value outsiderVal B 1 = 0 := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp [value, bundleValue, outsiderVal, h10]

/-- Agent `0` has value at most `1` under every allocation. -/
theorem outsider_value_zero_le (B : Fin 2 → Fin 2) : value outsiderVal B 0 ≤ 1 := by
  have hsum : ∑ g, outsiderVal 0 g = 1 := by
    simp [outsiderVal]
  rw [← hsum]
  unfold value bundleValue
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    fun g _ _ => outsiderVal_nonneg 0 g

/-- T3a: the outsider allocation is `IsMaxNashWelfare`. -/
theorem t3_isMaxNashWelfare : IsMaxNashWelfare outsiderVal outsiderAlloc := by
  have hv0 : value outsiderVal outsiderAlloc 0 = 1 := by
    have hb : bundle outsiderAlloc 0 = {0} := by decide
    simp [value, bundleValue, hb, outsiderVal]
  have hsub : ∀ B, positiveAgents outsiderVal B ⊆ {0} := by
    intro B i hi
    rw [mem_positiveAgents] at hi
    rw [Finset.mem_singleton]
    by_contra hne
    have h1 : i = 1 := by fin_cases i <;> simp_all
    rw [h1, outsider_value_one] at hi
    exact lt_irrefl 0 hi
  have hA : positiveAgents outsiderVal outsiderAlloc = {0} := by
    refine Finset.Subset.antisymm (hsub _) ?_
    rw [Finset.singleton_subset_iff, mem_positiveAgents, hv0]
    norm_num
  intro B
  rw [hA]
  refine ⟨Finset.card_le_card (hsub B), fun hcard => ?_⟩
  have hB : positiveAgents outsiderVal B = {0} :=
    Finset.eq_of_subset_of_card_le (hsub B) hcard.ge
  simp only [positiveWelfare, hA, hB, Finset.prod_singleton, hv0]
  exact outsider_value_zero_le B

/-- T3b: it is not a source outcome, because the source gives outsiders nothing. -/
theorem t3_not_isSource : ¬ IsSourceMaxNashWelfare outsiderVal outsiderAlloc := by
  rintro ⟨S, h⟩
  have hS := h.positiveAgents_eq outsiderVal_nonneg
  have h1 : (1 : Fin 2) ∈ positiveAgents outsiderVal outsiderAlloc := by
    rw [hS]
    exact h.2.1 1
  rw [mem_positiveAgents, outsider_value_one] at h1
  exact lt_irrefl 0 h1

/-! ### T4: entirely worthless goods -/

/-- One agent and one good that nobody values. -/
def worthlessVal : Fin 1 → Fin 1 → ℝ := fun _ _ => 0

/-- T4a: every allocation is `IsMaxNashWelfare` in the worthless economy. -/
theorem t4_all_isMaxNashWelfare (A : Fin 1 → Fin 1) : IsMaxNashWelfare worthlessVal A := by
  have hpos : ∀ B : Fin 1 → Fin 1, positiveAgents worthlessVal B = ∅ := by
    intro B
    ext i
    simp [mem_positiveAgents, value, bundleValue, worthlessVal]
  intro B
  simp [positiveWelfare, hpos]

/-- T4b: the literal source solution selects nothing in the worthless economy. -/
theorem t4_no_source (A : Fin 1 → Fin 1) : ¬ IsSourceMaxNashWelfare worthlessVal A := by
  intro h
  have hiff := exists_isSourceMaxNashWelfare_iff (v := worthlessVal) (fun _ _ => le_rfl)
  rcases hiff.mp ⟨A, h⟩ with ⟨i, g, hpos⟩ | hγ
  · exact lt_irrefl 0 hpos
  · exact hγ.false 0

/-- T4c: the completed solution selects every allocation, and each is EF1 and Pareto
optimal. -/
theorem t4_completed (A : Fin 1 → Fin 1) :
    IsCompletedSourceMaxNashWelfare worthlessVal A ∧ IsEF1 worthlessVal A ∧
      IsParetoOptimal worthlessVal A := by
  have hv : ∀ i g, 0 ≤ worthlessVal i g := fun _ _ => le_rfl
  have hc : IsCompletedSourceMaxNashWelfare worthlessVal A :=
    Or.inr ((isLargestPositiveSet_empty_iff hv).mpr fun _ _ => rfl)
  exact ⟨hc, hc.isEF1 hv, hc.isParetoOptimal hv⟩

/-- T4d: with no goods the source solution is defined (`S = ∅`). -/
theorem t4_no_goods_source :
    ∃ A, IsSourceMaxNashWelfare (fun (_ : Fin 1) (_ : Fin 0) => (0 : ℝ)) A :=
  (exists_isSourceMaxNashWelfare_iff fun _ _ => le_rfl).mpr (Or.inr inferInstance)

/-! ### T5: the general API -/

/-- T5a: the packaged source theorem for an arbitrary finite economy. -/
theorem t5_general {ι γ : Type*} [Finite ι] [Fintype γ] [DecidableEq ι] [DecidableEq γ]
    [Nonempty ι] (v : ι → γ → ℝ) (hv : ∀ i g, 0 ≤ v i g) :
    ∃ A, IsCompletedSourceMaxNashWelfare v A ∧ IsEF1 v A ∧ IsParetoOptimal v A := by
  obtain ⟨hex, hall⟩ := exists_isCompletedSourceMaxNashWelfare_isEF1_isParetoOptimal hv
  obtain ⟨A, hA⟩ := hex
  exact ⟨A, hA, hall A hA⟩

/-- T5b: every tie choice of stage 1 is served: each largest nonempty positive set has a
source outcome, which is EF1 and Pareto optimal. -/
theorem t5_every_tie_choice {ι γ : Type*} [Finite ι] [Fintype γ] [DecidableEq ι]
    [DecidableEq γ] (v : ι → γ → ℝ) (hv : ∀ i g, 0 ≤ v i g) (S : Finset ι)
    (hS : IsLargestPositiveSet v S) (hne : S.Nonempty) :
    ∃ A, IsSourceMaxNashWelfareFor v S A ∧ IsEF1 v A ∧ IsParetoOptimal v A := by
  obtain ⟨A, hA⟩ := hS.exists_isSourceMaxNashWelfareFor (Or.inl hne)
  exact ⟨A, hA, hA.isEF1 hv, hA.isParetoOptimal hv⟩

end

end MathlibExtTest.GameTheory.FairDivision.MaxNashWelfareSource
