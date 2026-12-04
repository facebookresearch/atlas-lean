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
import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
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

/-- T1b: giving the good to agent `1` is selected by the source solution for `S = {1}`. -/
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

/-- T1c: giving the good to agent `0` is EF1 and Pareto optimal. -/
theorem t1_isEF1_isParetoOptimal :
    IsEF1 twoStageGapVal twoStageGapAlloc ∧ IsParetoOptimal twoStageGapVal twoStageGapAlloc :=
  ⟨twoStageGap_isSourceMaxNashWelfareFor.isEF1 twoStageGap_nonneg,
    twoStageGap_isSourceMaxNashWelfareFor.isParetoOptimal twoStageGap_nonneg⟩

/-- T1d: giving the good to agent `0` is not envy-free. -/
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

/-- T2b (failing control): with `K = 1`, giving the good to agent `0` is not an
`IsMaxNashWelfare` allocation for the rescaled weights. -/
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

/-- T3b: the outsider allocation is not a source MNW allocation. -/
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

/-- T4d: with one agent and no goods, some allocation is a source MNW allocation. -/
theorem t4_no_goods_source :
    ∃ A, IsSourceMaxNashWelfare (fun (_ : Fin 1) (_ : Fin 0) => (0 : ℝ)) A :=
  (exists_isSourceMaxNashWelfare_iff fun _ _ => le_rfl).mpr (Or.inr inferInstance)

/-! ### T5: the general API -/

/-- T5a: for finitely many goods, at least one of finitely many agents and nonnegative item
weights, some allocation is selected by the completed solution, and it is EF1 and Pareto
optimal. -/
theorem t5_general {ι γ : Type*} [Finite ι] [Fintype γ] [DecidableEq ι] [DecidableEq γ]
    [Nonempty ι] (v : ι → γ → ℝ) (hv : ∀ i g, 0 ≤ v i g) :
    ∃ A, IsCompletedSourceMaxNashWelfare v A ∧ IsEF1 v A ∧ IsParetoOptimal v A := by
  obtain ⟨hex, hall⟩ := exists_isCompletedSourceMaxNashWelfare_isEF1_isParetoOptimal hv
  obtain ⟨A, hA⟩ := hex
  exact ⟨A, hA, hall A hA⟩

/-- T5b: for nonnegative item weights and every nonempty largest simultaneously positive set
`S`, some allocation is selected by the source solution for `S`, and it is EF1 and Pareto
optimal. -/
theorem t5_every_tie_choice {ι γ : Type*} [Finite ι] [Fintype γ] [DecidableEq ι]
    [DecidableEq γ] (v : ι → γ → ℝ) (hv : ∀ i g, 0 ≤ v i g) (S : Finset ι)
    (hS : IsLargestPositiveSet v S) (hne : S.Nonempty) :
    ∃ A, IsSourceMaxNashWelfareFor v S A ∧ IsEF1 v A ∧ IsParetoOptimal v A := by
  obtain ⟨A, hA⟩ := hS.exists_isSourceMaxNashWelfareFor (Or.inl hne)
  exact ⟨A, hA, hA.isEF1 hv, hA.isParetoOptimal hv⟩

/-! ### T6: `redirectInto` on three agents and two goods -/

/-- Good `0` belongs to agent `1`, good `1` to agent `2`. -/
def redirectOwners : Fin 2 → Fin 3 := fun g => if g = 0 then 1 else 2

/-- T6a: with `S = {0, 1}` and fallback `0`, good `0` stays with agent `1` and good `1` moves
from agent `2` to agent `0`. -/
theorem t6_redirectInto :
    redirectInto ({0, 1} : Finset (Fin 3)) 0 redirectOwners = fun g => if g = 0 then 1 else 0 := by
  funext g
  fin_cases g <;> decide

/-- T6b: the result differs from not redirecting at all and from sending every good to the
fallback agent. -/
theorem t6_redirectInto_not_trivial :
    redirectInto ({0, 1} : Finset (Fin 3)) 0 redirectOwners ≠ redirectOwners ∧
      redirectInto ({0, 1} : Finset (Fin 3)) 0 redirectOwners ≠ fun _ => 0 := by
  rw [t6_redirectInto]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h1 := congrFun h 1
    simp [redirectOwners] at h1
  · have h0 := congrFun h 0
    simp at h0

/-- T6c (failing control): with a fallback agent outside `S`, a redirected good can land
outside `S`. -/
theorem t6_fallback_outside :
    redirectInto ({0} : Finset (Fin 2)) 1 (fun _ : Fin 1 => 1) 0 ∉ ({0} : Finset (Fin 2)) := by
  decide

/-! ### T7: signed weights (failing controls for the nonnegativity hypothesis) -/

/-- Each of two agents values its own good at `1` and the other good at `-3`. -/
def signedVal : Fin 2 → Fin 2 → ℝ := fun i g => if i = g then 1 else -3

/-- Each agent receives its own good. -/
def signedOwn : Fin 2 → Fin 2 := fun g => g

/-- The two goods are swapped. -/
def signedSwap : Fin 2 → Fin 2 := fun g => if g = 0 then 1 else 0

/-- Bundle value under `signedVal`, written as a sum over the two goods. -/
theorem signed_value (B : Fin 2 → Fin 2) (i : Fin 2) :
    value signedVal B i =
      (if B 0 = i then signedVal i 0 else 0) + (if B 1 = i then signedVal i 1 else 0) := by
  simp only [value, bundleValue, bundle, Finset.sum_filter, Fin.sum_univ_two]

/-- Agent values under `signedSwap` are `-3` and `-3`; under `signedOwn` they are `1`
and `1`. -/
theorem t7_values :
    value signedVal signedSwap 0 = -3 ∧ value signedVal signedSwap 1 = -3 ∧
      value signedVal signedOwn 0 = 1 ∧ value signedVal signedOwn 1 = 1 := by
  simp [signed_value, signedVal, signedSwap, signedOwn]

/-- Every allocation has product of the two values at most `9`. -/
theorem t7_prod_le (B : Fin 2 → Fin 2) : ∏ i, value signedVal B i ≤ 9 := by
  rw [Fin.prod_univ_two, signed_value, signed_value]
  rcases Fin.exists_fin_two.mp ⟨B 0, rfl⟩ with h0 | h0 <;>
    rcases Fin.exists_fin_two.mp ⟨B 1, rfl⟩ with h1 | h1 <;>
    norm_num [h0, h1, signedVal]

/-- T7a: with signed weights, swapping the goods is selected by the source solution for the
full set of agents, yet no agent has positive value and the swap is not Pareto optimal. -/
theorem t7_signed_selection :
    IsSourceMaxNashWelfareFor signedVal Finset.univ signedSwap ∧
      positiveAgents signedVal signedSwap = ∅ ∧ ¬ IsParetoOptimal signedVal signedSwap := by
  obtain ⟨s0, s1, o0, o1⟩ := t7_values
  refine ⟨⟨⟨⟨signedOwn, fun i _ => ?_⟩, fun T _ => Finset.card_le_card (Finset.subset_univ T)⟩,
    fun _ => Finset.mem_univ _, fun B _ => ?_⟩, ?_, ?_⟩
  · rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
    · rw [o0]
      norm_num
    · rw [o1]
      norm_num
  · rw [Fin.prod_univ_two, Fin.prod_univ_two, s0, s1]
    have := t7_prod_le B
    rw [Fin.prod_univ_two] at this
    linarith
  · ext i
    rw [mem_positiveAgents]
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
    · rw [s0]
      norm_num
    · rw [s1]
      norm_num
  · intro h
    apply h
    refine ⟨signedOwn, fun i => ?_, 0, ?_⟩
    · rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
      · rw [s0, o0]
        norm_num
      · rw [s1, o1]
        norm_num
    · rw [s0, o0]
      norm_num

/-- Agent `0` values goods `0` and `1` at `2` and `-1`; agent `1` values both at `0`. -/
def signedRedirectVal : Fin 2 → Fin 2 → ℝ := fun i g =>
  if i = 0 then (if g = 0 then 2 else -1) else 0

/-- T7b: with signed weights, redirecting into `S = {0}` with fallback `0` can strictly lower
its support product. -/
theorem t7_signed_redirect_lowers :
    ∏ i ∈ ({0} : Finset (Fin 2)), value signedRedirectVal (redirectInto {0} 0 signedOwn) i <
      ∏ i ∈ ({0} : Finset (Fin 2)), value signedRedirectVal signedOwn i := by
  have hown : bundle signedOwn 0 = {0} := by decide
  have hred : bundle (redirectInto ({0} : Finset (Fin 2)) 0 signedOwn) 0 = Finset.univ := by
    decide
  simp only [Finset.prod_singleton, value, hown, hred, bundleValue, Fin.sum_univ_two,
    Finset.sum_singleton, signedRedirectVal]
  norm_num

end

end MathlibExtTest.GameTheory.FairDivision.MaxNashWelfareSource
