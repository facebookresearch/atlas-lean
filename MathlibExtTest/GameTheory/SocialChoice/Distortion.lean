/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.Distortion
import MathlibExt.GameTheory.Matching.StableMechanism
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.Interval.Set.Infinite

/-! Tests for the distortion of a voting rule: the Borda rule elects the candidates of maximal
Borda score; the cardinal profile of the source's Proposition 1 derives the expected ranking
profile and gives a rule that always elects the first of two candidates distortion at least
`3/2`; and the family of rules electing the second of two candidates has unbounded distortion. -/

open MathlibExt.GameTheory.SocialChoice MathlibExt.GameTheory.SocialChoice.ArrowWanted
open MathlibExt.GameTheory.SocialChoice.Distortion MathlibExt.GameTheory.Matching.StableMechanism
open scoped ENNReal

namespace MathlibExtTest.GameTheory.SocialChoice.Distortion

/-- The Borda rule elects the candidates of maximal Borda score, by `scoringScore_bordaVector`. -/
example {C N : Type*} [Fintype C] [DecidableEq C] [Fintype N] (P : Profile C N) :
    bordaRule P = winners (fun a => (bordaScore P a : ℤ)) := by
  unfold bordaRule scoringRule
  congr 1
  funext a
  rw [← scoringScore_bordaVector]
  congr 1
  funext k
  push_cast
  ring

/-! ### The profile of Proposition 1 -/

/-- The ballot that ranks candidate `0` above candidate `1`. -/
private def b01 : MathlibExt.Order.StrictTotalOrder (Fin 2) := rankOrder ![0, 1] (by decide)

/-- The ballot that ranks candidate `1` above candidate `0`. -/
private def b10 : MathlibExt.Order.StrictTotalOrder (Fin 2) := rankOrder ![1, 0] (by decide)

/-- Voters `0` and `2` rank candidate `0` first, voter `1` ranks candidate `1` first. -/
private def prop1P : Profile (Fin 2) (Fin 3) := ![b01, b10, b01]

/-- The utilities `(3, 2)`, `(0, 5)`, `(3, 2)`, each with sum `5`. -/
private def prop1U : CardinalProfile (Fin 2) (Fin 3) := ![![3, 2], ![0, 5], ![3, 2]]

private theorem prop1_isDerived : IsDerived prop1U prop1P := by
  intro i j₁ j₂ h
  fin_cases i <;> fin_cases j₁ <;> fin_cases j₂ <;> simp_all [prop1U, prop1P] <;>
    exact Nat.zero_lt_one

private theorem prop1_sum : ∀ i, ∑ j, prop1U i j = 5 := by
  intro i
  fin_cases i <;> simp [prop1U, Fin.sum_univ_two]

private theorem prop1_total0 : totalUtility prop1U 0 = 6 := by
  simp [totalUtility, prop1U, Fin.sum_univ_three]

private theorem prop1_total1 : totalUtility prop1U 1 = 9 := by
  simp [totalUtility, prop1U, Fin.sum_univ_three]

/-- At this profile the rule that always elects candidate `0` attains the ratio `9 / 6`, so its
distortion with three voters and two candidates is at least `3 / 2`. -/
example :
    (3 / 2 : ℝ≥0∞) ≤ distortion fun _ : Profile (Fin 2) (Fin 3) => ({0} : Finset (Fin 2)) := by
  refine le_trans ?_ (le_iSup_of_le prop1U (le_iSup_of_le 5 (le_iSup_of_le (by norm_num)
    (le_iSup_of_le prop1_sum (le_iSup_of_le prop1P (le_iSup_of_le prop1_isDerived le_rfl))))))
  rw [Finset.iInf_singleton, prop1_total0]
  have hnum : (9 : ℝ≥0∞) ≤ ⨆ j, (totalUtility prop1U j : ℝ≥0∞) :=
    le_iSup_of_le 1 (by rw [prop1_total1]; norm_num)
  have h96 : (3 / 2 : ℝ≥0∞) = 9 / 6 := by
    rw [ENNReal.div_eq_div_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  rw [h96]
  exact ENNReal.div_le_div_right hnum _

/-! ### A family with unbounded distortion -/

/-- The rule that elects candidate `1`, whenever there is one. -/
private noncomputable def electOne (m n : ℕ) (_ : Profile (Fin m) (Fin n)) : Finset (Fin m) :=
  Finset.univ.filter fun c => c.val = 1

/-- With two candidates, every voter giving utility `1` to candidate `0` and `0` to candidate `1`
gives `electOne` distortion `∞`, for every positive number of voters. -/
private theorem distortion_electOne {n : ℕ} (hn : 1 ≤ n) : distortion (electOne 2 n) = ⊤ := by
  let u : CardinalProfile (Fin 2) (Fin n) := fun _ => ![1, 0]
  let P : Profile (Fin 2) (Fin n) := fun _ => b01
  have hder : IsDerived u P := by
    intro i j₁ j₂ h
    fin_cases j₁ <;> fin_cases j₂ <;> simp_all [u, P]
    exact Nat.zero_lt_one
  have hsum : ∀ i, ∑ j, u i j = 1 := fun i => by simp [u, Fin.sum_univ_two]
  refine top_le_iff.1 (le_trans ?_ (le_iSup_of_le u (le_iSup_of_le 1 (le_iSup_of_le le_rfl
    (le_iSup_of_le hsum (le_iSup_of_le P (le_iSup_of_le hder le_rfl)))))))
  have hwin : electOne 2 n P = {1} := by
    ext c
    fin_cases c <;> simp [electOne]
  have h1 : totalUtility u 1 = 0 := by simp [totalUtility, u]
  have h0 : totalUtility u 0 = n := by simp [totalUtility, u]
  rw [hwin, Finset.iInf_singleton, h1, Nat.cast_zero]
  have hpos : (⨆ j, (totalUtility u j : ℝ≥0∞)) ≠ 0 := by
    refine ne_of_gt (lt_of_lt_of_le ?_ (le_iSup_of_le 0 le_rfl))
    rw [h0]
    exact_mod_cast hn
  rw [ENNReal.div_zero hpos]

/-- The family `electOne` has unbounded distortion: with two candidates, its distortion is `∞`
for every positive number of voters. -/
example : HasUnboundedDistortion electOne := by
  refine ⟨2, fun k => (Set.Ici_infinite 1).mono fun n hn => ?_⟩
  rw [Set.mem_ofPred_eq, distortion_electOne hn]
  exact ENNReal.coe_lt_top

end MathlibExtTest.GameTheory.SocialChoice.Distortion
