/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.WrightFisherViabilitySelection
import Domains.Biology.PopulationGenetics.WrightFisherChain
import MathlibExt.Probability.FiniteMarkovChainConstruction

/-!
# Tests for the Wright–Fisher chain with viability selection

* With one adult (`N = 1`, two genes), the population with one copy of `A` moves to `0`, `1` or
  `2` copies with probabilities proportional to `w_aa`, `2 w_Aa` and `w_AA`, and its fixation
  probability is `w_AA / (w_AA + w_aa)`.
* With one adult and equal viabilities, that row is `(1/4, 1/2, 1/4)`, the row of the neutral
  Wright–Fisher chain on two genes (`wrightFisher 2`).
* The canonical chain of the matrix started at `i` fixes `A` with probability `u_i`.
-/

open MeasureTheory ProbabilityTheory
open MathlibExt.Probability.FiniteMarkovChain
open MathlibExt.Probability.MarkovChainConstruction
open MathlibExt.Biology.PopulationGenetics.Selection (diploidMeanFitness)
open MathlibExt.Biology.PopulationGenetics.WrightFisherChain (wrightFisher wrightFisher_prob coe_z)
open Domains.Biology.PopulationGenetics.WrightFisherViabilitySelection

namespace DomainsTest.Biology.PopulationGenetics.WrightFisherViabilitySelection

/-- With one adult, from one copy of `A` the next state is `0`, `1` or `2` with probabilities
`w_aa / s`, `2 w_Aa / s` and `w_AA / s`, where `s = w_AA + 2 w_Aa + w_aa`. -/
private theorem transitionProb_one (w : Viabilities) :
    transitionProb 1 w 1 0 = w.aa / (w.AA + 2 * w.Aa + w.aa) ∧
      transitionProb 1 w 1 1 = 2 * w.Aa / (w.AA + 2 * w.Aa + w.aa) ∧
      transitionProb 1 w 1 2 = w.AA / (w.AA + 2 * w.Aa + w.aa) := by
  have := w.AA_pos
  have := w.Aa_nonneg
  have := w.aa_pos
  have h1 : w.aa + w.AA + w.Aa * 2 ≠ 0 := by positivity
  have h2 : w.Aa * 2 + w.AA + w.aa ≠ 0 := by positivity
  have h3 : w.AA + w.Aa * 2 + w.aa ≠ 0 := by positivity
  have h4 : w.AA + 2 * w.Aa + w.aa ≠ 0 := by positivity
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp [transitionProb, trinomialProb, Finset.sum_range_succ, diploidMeanFitness,
      Fin.sum_univ_two]
    field_simp
    ring

/-- With one adult, the fixation probability from one copy of `A` is `w_AA / (w_AA + w_aa)`: the
population fixes `A` exactly when the first change of state goes up. -/
example (w : Viabilities) : fixationProb 1 w 1 = w.AA / (w.AA + w.aa) := by
  have := w.AA_pos
  have := w.Aa_nonneg
  have := w.aa_pos
  obtain ⟨h0, h1, h2⟩ := transitionProb_one w
  set r := w.AA / (w.AA + w.aa)
  let f : ℕ → ℝ := fun n => if n = 0 then 0 else if n = 1 then r else 1
  have hx := (fixationProb_spec (N := 1) one_pos w).2.2.2 (fun j => f j) (by simp [f])
    (by simp [f]) (fun i hi0 hi2 => by
      have hv : ((1 : Fin (2 * 1 + 1)) : ℕ) = 1 := rfl
      obtain rfl : i = 1 := Fin.ext (by rw [hv]; omega)
      simp only [viabilityWF_prob, hv]
      rw [Fin.sum_univ_eq_sum_range (fun n => transitionProb 1 w 1 n * f n) (2 * 1 + 1)]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, h0, h1, h2, f]
      have hs : w.AA + 2 * w.Aa + w.aa ≠ 0 := by positivity
      have hr : w.AA + w.aa ≠ 0 := by positivity
      simp only [one_ne_zero, ite_false, ite_true, OfNat.ofNat_ne_zero,
        OfNat.ofNat_ne_one, zero_add, mul_zero, mul_one, r]
      field_simp
      ring)
  have := congrFun hx 1
  simpa [f] using this.symm

/-- With one adult and equal viabilities, row `1` of the matrix is the row of the neutral
Wright–Fisher chain on two genes, `(1/4, 1/2, 1/4)`. -/
example (w : Viabilities) (hAa : w.Aa = w.AA) (haa : w.aa = w.AA) (j : Fin (2 * 1 + 1)) :
    (viabilityWF 1 w).prob 1 j = (wrightFisher (2 * 1)).prob 1 j := by
  have := w.AA_pos
  obtain ⟨h0, h1, h2⟩ := transitionProb_one w
  rw [viabilityWF_prob, wrightFisher_prob, coe_z]
  fin_cases j
  · norm_num
    rw [h0, hAa, haa]
    field_simp
    ring
  · norm_num
    rw [h1, hAa, haa]
    field_simp
    ring
  · norm_num
    rw [h2, hAa, haa]
    field_simp
    ring

/-- The canonical chain of the matrix started with `i` copies of `A` fixes `A` with probability
`u_i`. -/
example (N : ℕ) (w : Viabilities) (i : Fin (2 * N + 1)) :
    (markovChainMeasure (finiteChainKernel (viabilityWF N w)) (Measure.dirac i)).real
        {ω | ∃ t, ω t = Fin.last (2 * N)} = fixationProb N w i :=
  measureReal_exists_eq_last (isFiniteMarkovChain_markovChainMeasure (viabilityWF N w) i)
    (ae_eval_zero_markovChainMeasure (viabilityWF N w) i)

end DomainsTest.Biology.PopulationGenetics.WrightFisherViabilitySelection
