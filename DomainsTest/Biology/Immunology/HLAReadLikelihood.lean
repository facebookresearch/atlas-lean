/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Immunology.HLAReadLikelihood

/-! # Exact examples for the HLA read-likelihood posterior -/

noncomputable section

namespace DomainsTest.Biology.Immunology.HLAReadLikelihood

open Domains.Biology.Immunology.HLAReadLikelihood
open Domains.Biology.StatisticalGenetics.ReadMixtureContamination
open MathlibExt.Probability.Statistics.Bayesian
open scoped NNReal

private theorem q10 : phredErrorProb 10 = 1 / 10 := by norm_num [phredErrorProb]
private theorem q20 : phredErrorProb 20 = 1 / 100 := by norm_num [phredErrorProb]
private theorem q30 : phredErrorProb 30 = 1 / 1000 := by norm_num [phredErrorProb]

-- At Q30 the four masses for an underlying G are checked separately, not just summed.
example : emission 30 2 0 = 1 / 3000 ∧ emission 30 2 1 = 1 / 3000 ∧
    emission 30 2 2 = 999 / 1000 ∧ emission 30 2 3 = 1 / 3000 := by
  norm_num [emission_eq, q30]

example : emission 0 0 0 = 0 ∧ emission 0 0 1 = 1 / 3 := by
  norm_num [emission_eq, phredErrorProb]

private def oneBase (b : Fin 4) (q : ℝ≥0) : ReadEnd := ⟨1, fun _ => b, fun _ => q⟩

-- A paired observation (A at Q10, C at Q20). Only the first end distinguishes the alleles.
private def pair : ReadPair Bool where
  left := oneBase 0 10
  right := oneBase 1 20
  insertSize := 150
  alignment a := some (fun _ => if a then 0 else 2, fun _ => 1)

private def run : List ℕ := [150, 151, 150]

private theorem pair_eval (a : Bool) : pairLikelihood run pair a =
    emission 10 (if a then 0 else 2) 0 * emission 20 1 1 * (2 / 3) := by
  change (∏ _ : Fin 1, emission 10 (if a then 0 else 2) 0) *
    (∏ _ : Fin 1, emission 20 1 1) * insertFrequency run 150 = _
  norm_num [insertFrequency, run, List.count_cons]

private theorem pair_true : pairLikelihood run pair true = 297 / 500 := by
  norm_num [pair_eval, emission_eq, q10, q20]

private theorem pair_false : pairLikelihood run pair false = 11 / 500 := by
  norm_num [pair_eval, emission_eq, q10, q20]

-- Three matches in the insert histogram would give different answers from the two above.
example : insertFrequency run 150 = 2 / 3 ∧ insertFrequency run 149 = 0 := by
  norm_num [insertFrequency, run, List.count_cons]

private def prior (a : Bool) : ℝ := if a then 1 / 31 else 30 / 31

-- The prior flips the first winner despite the 27:1 sequence likelihood ratio.
private theorem first_probs : posterior prior run [pair] false = 10 / 19 ∧
    posterior prior run [pair] true = 9 / 19 := by
  norm_num [posterior, finitePosterior, finiteEvidence, cohortLikelihood_eq_prod,
    Fintype.sum_bool, pair_false, pair_true, prior]

example : ∑ a, posterior prior run [pair] a = 1 := by
  norm_num [Fintype.sum_bool, first_probs.1, first_probs.2]

-- Repeating the observation squares the likelihood ratio; it is not deduplicated.
example : posterior prior run [pair, pair] true = 243 / 253 := by
  norm_num [posterior, finitePosterior, finiteEvidence, cohortLikelihood_eq_prod,
    Fintype.sum_bool, pair_false, pair_true, prior]

private theorem shared_weights : secondWeight run pair false false = 1 / 2 ∧
    secondWeight run pair false true = 27 / 28 := by
  have aligned (a : Bool) : (pair.alignment a).isSome = true := rfl
  norm_num [secondWeight, aligned, pair_false, pair_true]

private theorem second_scores : secondScore prior run [pair] false false = 33 / 3100 ∧
    secondScore prior run [pair] false true = 8019 / 434000 := by
  norm_num [secondScore, shared_weights.1, shared_weights.2, prior, pair_true, pair_false]

-- Exact strict margins in both comparisons; the second winner differs from the first.
example : IsAlleleCall prior run [pair] false true ∧
    ¬ IsAlleleCall prior run [pair] true false := by
  have he : 0 < finiteEvidence prior (cohortLikelihood run [pair]) := by
    norm_num [finiteEvidence, Fintype.sum_bool, prior, cohortLikelihood_eq_prod, pair_false, pair_true]
  norm_num [IsAlleleCall, he, isMaxOn_iff, Bool.forall_bool, first_probs.1, first_probs.2,
    second_scores.1, second_scores.2]

private def partialPair : ReadPair Bool where
  left := oneBase 0 10
  right := ⟨2, fun _ => 3, fun _ => 30⟩
  insertSize := 150
  alignment a := if a then some (fun _ => 0, fun _ => 3) else none

-- Unequal end lengths: a missed alignment pays for all three bases, even if the insert
-- was never seen. A candidate-only alignment is not discounted against that missed alignment.
example : pairLikelihood [] partialPair false = ((10 : ℝ) ^ (-9.3 : ℝ) / 3) ^ 3 := by
  change unalignedPenalty 1 2 = _
  norm_num [unalignedPenalty, phredErrorProb]

example : secondWeight run partialPair false true = 1 := by
  simp [secondWeight, partialPair]

-- An empty calibration run assigns zero evidence to two aligned candidates, not a uniform law.
example (a : Bool) : posterior prior [] [pair] a = 0 := by
  cases a <;> simp [posterior, finitePosterior, cohortLikelihood_eq_prod, pairLikelihood, pair,
    insertFrequency]

private def q0Pair : ReadPair Bool where
  left := oneBase 0 0
  right := oneBase 1 20
  insertSize := 150
  alignment _ := some (fun _ => 0, fun _ => 1)

-- Both alleles have prior 1/2 and both align; the insert was observed. A Q0 match is
-- impossible under either allele, so even a tie cannot justify a call in either pass.
example : ¬ ∃ w a : Bool, IsAlleleCall (fun _ => 1 / 2) run [q0Pair] w a := by
  have hz (a : Bool) : pairLikelihood run q0Pair a = 0 := by
    change (∏ _ : Fin 1, emission 0 0 0) * (∏ _ : Fin 1, emission 20 1 1) *
      insertFrequency run 150 = 0
    norm_num [emission_eq, phredErrorProb]
  have he : finiteEvidence (fun _ => 1 / 2) (cohortLikelihood run [q0Pair]) = 0 := by
    norm_num [finiteEvidence, cohortLikelihood_eq_prod, hz]
  rintro ⟨w, a, h⟩
  exact (not_lt_of_ge he.le) h.1

-- With no reads, a normalized prior is unchanged.
example (a : Bool) : posterior prior run [] a = prior a := by
  cases a <;> norm_num [posterior, finitePosterior, finiteEvidence, cohortLikelihood_eq_prod,
    Fintype.sum_bool, prior]

end DomainsTest.Biology.Immunology.HLAReadLikelihood
