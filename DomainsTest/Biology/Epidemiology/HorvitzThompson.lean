/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Epidemiology.HorvitzThompson
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Concrete Horvitz–Thompson unbiasedness tests

Two units have unequal treatment probabilities and a treatment interaction. The sparse graph
includes the nonzero spillover into the second unit and excludes the reverse edge; the dense
graph also permits a negative reverse spillover. Both examples derive numerical expectations
for the direct and indirect estimators from
`WantedExt.Biology.HorvitzThompsonWanted.horvitzThompsonADE_AIE_unbiased`.

Source: Y. Hu, S. Li and S. Wager, "Average direct and indirect causal effects under
interference", Biometrika (2022), Appendix A, Equations (A1)–(A3) and Theorem 2 with its proof,
https://doi.org/10.1093/biomet/asac008.
-/

@[expose] public section

namespace DomainsTest.Biology.Epidemiology.HorvitzThompson

open scoped BigOperators
open WantedExt.Biology.AverageCausalEffectsWanted
open WantedExt.Biology.HorvitzThompsonWanted

example :
    let probabilities : Fin 2 → ℝ := ![1 / 3, 2 / 3]
    let sparseOutcomes : Fin 2 → (Fin 2 → Bool) → ℝ :=
      ![fun w => if w 0 then 2 else -1,
        fun w => 5 + (if w 1 then 4 else 0) + (if w 0 && w 1 then 6 else 0)]
    let sparseGraph : Fin 2 → Fin 2 → Bool :=
      fun i j => i == j || (i == 0 && j == 1)
    designExpectation (bernoulliWeight probabilities)
      (horvitzThompsonADE sparseOutcomes probabilities) = 9 / 2 ∧
    designExpectation (bernoulliWeight probabilities)
      (horvitzThompsonAIE sparseOutcomes probabilities sparseGraph) = 2 := by
  intro probabilities sparseOutcomes sparseGraph
  have hπ : ∀ i, 0 < probabilities i ∧ probabilities i < 1 := by
    intro i
    fin_cases i <;> norm_num [probabilities]
  have hE : ∀ (i j : Fin 2) (w : Fin 2 → Bool), sparseGraph i j = false →
      sparseOutcomes j (Function.update w i true) =
        sparseOutcomes j (Function.update w i false) := by
    intro i j w h
    fin_cases i <;> fin_cases j <;> simp_all [sparseGraph, sparseOutcomes]
  have h := horvitzThompsonADE_AIE_unbiased 2 (by norm_num) sparseOutcomes
    probabilities hπ sparseGraph hE
  have hd : averageDirectEffect sparseOutcomes (bernoulliWeight probabilities) = 9 / 2 := by
    unfold averageDirectEffect designExpectation
    simp only [Fin.sum_univ_two]
    rw [← (finTwoArrowEquiv Bool).symm.sum_comp,
      ← (finTwoArrowEquiv Bool).symm.sum_comp]
    norm_num [Fintype.sum_prod_type, Fintype.sum_bool, bernoulliWeight, Fin.prod_univ_two,
      probabilities, sparseOutcomes, finTwoArrowEquiv]
  have hi : averageIndirectEffect sparseOutcomes (bernoulliWeight probabilities) = 2 := by
    unfold averageIndirectEffect designExpectation
    simp only [Fin.sum_univ_two]
    have h0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
    have h1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
    rw [h0, h1]
    simp only [Finset.sum_singleton]
    rw [← (finTwoArrowEquiv Bool).symm.sum_comp,
      ← (finTwoArrowEquiv Bool).symm.sum_comp]
    norm_num [Fintype.sum_prod_type, Fintype.sum_bool, bernoulliWeight, Fin.prod_univ_two,
      probabilities, sparseOutcomes, finTwoArrowEquiv]
  exact ⟨h.1.trans hd, h.2.trans hi⟩

example :
    let probabilities : Fin 2 → ℝ := ![1 / 3, 2 / 3]
    let denseOutcomes : Fin 2 → (Fin 2 → Bool) → ℝ :=
      ![fun w => (if w 0 then 2 else -1) + (if w 1 then -2 else 0),
        fun w => 5 + (if w 1 then 4 else 0) + (if w 0 && w 1 then 6 else 0)]
    designExpectation (bernoulliWeight probabilities)
      (horvitzThompsonADE denseOutcomes probabilities) = 9 / 2 ∧
    designExpectation (bernoulliWeight probabilities)
      (horvitzThompsonAIE denseOutcomes probabilities (fun _ _ => true)) = 1 := by
  intro probabilities denseOutcomes
  have hπ : ∀ i, 0 < probabilities i ∧ probabilities i < 1 := by
    intro i
    fin_cases i <;> norm_num [probabilities]
  have h := horvitzThompsonADE_AIE_unbiased 2 (by norm_num) denseOutcomes
    probabilities hπ (fun _ _ => true) (by simp)
  have hd : averageDirectEffect denseOutcomes (bernoulliWeight probabilities) = 9 / 2 := by
    unfold averageDirectEffect designExpectation
    simp only [Fin.sum_univ_two]
    rw [← (finTwoArrowEquiv Bool).symm.sum_comp,
      ← (finTwoArrowEquiv Bool).symm.sum_comp]
    norm_num [Fintype.sum_prod_type, Fintype.sum_bool, bernoulliWeight, Fin.prod_univ_two,
      probabilities, denseOutcomes, finTwoArrowEquiv]
  have hi : averageIndirectEffect denseOutcomes (bernoulliWeight probabilities) = 1 := by
    unfold averageIndirectEffect designExpectation
    simp only [Fin.sum_univ_two]
    have h0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
    have h1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
    rw [h0, h1]
    simp only [Finset.sum_singleton]
    rw [← (finTwoArrowEquiv Bool).symm.sum_comp,
      ← (finTwoArrowEquiv Bool).symm.sum_comp]
    norm_num [Fintype.sum_prod_type, Fintype.sum_bool, bernoulliWeight, Fin.prod_univ_two,
      probabilities, denseOutcomes, finTwoArrowEquiv]
  exact ⟨h.1.trans hd, h.2.trans hi⟩

end DomainsTest.Biology.Epidemiology.HorvitzThompson
