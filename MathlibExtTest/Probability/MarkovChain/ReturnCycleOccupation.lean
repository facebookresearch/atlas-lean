/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.MarkovChain.ReturnCycleOccupation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # The positive return and occupation counts in a period-two chain -/

open MeasureTheory ProbabilityTheory
open MathlibExt.Probability.MarkovChainConstruction MathlibExt.Probability.FiniteMarkovChain
open scoped ENNReal

namespace ReturnCycleTest

private def flip : StochasticMatrix 1 where
  prob i j := if i = j then 0 else 1
  nonneg i j := by split <;> norm_num
  row_sum i := by
    change (∑ j : Fin 2, if i = j then (0 : ℝ) else 1) = 1
    fin_cases i <;> norm_num [Fin.sum_univ_two]

private lemma flip_irreducible : flip.IsIrreducible := by
  intro i j
  have two (g : Fin (1 + 1) → ℝ) : ∑ k, g k = g 0 + g 1 := Fin.sum_univ_two g
  fin_cases i <;> fin_cases j
  · exact ⟨2, by decide, by norm_num [StochasticMatrix.matPow, flip, two]⟩
  · exact ⟨1, by decide, by norm_num [StochasticMatrix.matPow, flip, two]⟩
  · exact ⟨1, by decide, by norm_num [StochasticMatrix.matPow, flip, two]⟩
  · exact ⟨2, by decide, by norm_num [StochasticMatrix.matPow, flip, two]⟩

-- Starting from 0, the first positive return is two steps later. The other state is visited once
-- in that cycle. Counting an initial hit as a return would give the wrong answer here.
example :
    let μ := markovChainMeasure (finiteChainKernel flip) (Measure.dirac 0)
    let R := hittingAfter (fun k (ω : ℕ → Fin 2) ↦ ω k) ({0} : Set (Fin 2)) 1
    let t := ∫⁻ ω, ENat.toENNReal (R ω) ∂μ
    let v := ∫⁻ ω, ∑' k : ℕ, {p : ℕ → Fin 2 | (k : WithTop ℕ) < R p ∧ p k = 1}.indicator 1 ω ∂μ
    t.toReal = 2 ∧ v.toReal = 1 := by
  intro μ R t v
  obtain ⟨π, hstat, -, -, hcycle⟩ := flip.stationary_law_from_return_cycle flip_irreducible
  have he : π.val 0 = π.val 1 := by
    have h := hstat 1
    change (∑ i : Fin 2, π.val i * (if i = 1 then 0 else 1)) = π.val 1 at h
    simpa [Fin.sum_univ_two] using h
  have hsum := π.sum_one
  change (∑ i : Fin 2, π.val i) = 1 at hsum
  rw [Fin.sum_univ_two] at hsum
  obtain ⟨-, -, -, -, hv, ht⟩ := hcycle 0
  change π.val 0 = 1 / t.toReal at ht
  specialize hv 1
  change π.val 1 = v.toReal / t.toReal at hv
  have hn : t.toReal ≠ 0 := by intro h; rw [h, div_zero] at ht; linarith
  have ht' := (eq_div_iff hn).mp ht
  have hv' := (eq_div_iff hn).mp hv
  have h0 : π.val 0 = 1 / 2 := by linarith
  rw [h0] at ht'
  constructor
  · linarith
  · rw [← he, h0] at hv'; linarith

end ReturnCycleTest
