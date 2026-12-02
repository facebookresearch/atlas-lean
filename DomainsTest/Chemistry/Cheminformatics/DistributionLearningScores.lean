/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Chemistry.Cheminformatics.DistributionLearningScores

/-!
# Examples of completed benchmarks and single-batch fractions

A toy parser identifies two spellings of oxygen and rejects an invalid string. These examples
separate rational scores of zero from unfinished runs and distinguish counting occurrences,
canonical molecules, and canonical molecules outside the reference. The checks are named private
theorems so they are retained for kernel replay.
-/

@[expose] public section

namespace Domains.Chemistry.Cheminformatics.DistributionLearningScores

private def parse : String → Option String
  | "O" | "[OH2]" => some "O"
  | "C" => some "C"
  | "N" => some "N"
  | _ => none

private def batch := ["?", "O", "[OH2]", "C", "C", "N"]
private def valid := batch.filterMap parse
private def ref : Finset String := {"C"}

-- Six draws, five valid occurrences, three molecules, two novel molecules.
private theorem batch_fractions : validityFraction parse batch = 5 / 6 ∧
    uniquenessFraction valid = 3 / 5 ∧ noveltyFraction ref valid.toFinset = 2 / 3 := by
  decide +kernel

private theorem batch_products : validityFraction parse batch * uniquenessFraction valid = 3 / 6 ∧
    validityFraction parse batch * uniquenessFraction valid * noveltyFraction ref valid.toFinset =
      2 / 6 := by
  unfold valid
  rw [validity_mul_uniqueness_mul_novelty parse ref (xs := batch) (by decide +kernel),
    validity_mul_uniqueness parse (xs := batch) (by decide +kernel)]
  decide +kernel

private theorem permuted_batch : validityFraction parse batch.reverse = 5 / 6 ∧
    uniquenessFraction (batch.reverse.filterMap parse) = 3 / 5 ∧
    noveltyFraction ref (batch.reverse.filterMap parse).toFinset = 2 / 3 := by
  decide +kernel

private theorem enlarged_reference : noveltyFraction {"C", "N"} valid.toFinset = 1 / 3 ∧
    noveltyFraction {"C", "N"} valid.toFinset < noveltyFraction ref valid.toFinset := by
  decide +kernel

private def draws := ["?", "O", "?", "[OH2]", "C", "N"]

-- Quota three is reached after three raw draws, five draws for three valid parses, and six
-- draws for three distinct molecules. Extending the observation must not rescore uniqueness.
private theorem three_stopping_rules : validityScore 3 parse (draws.take 2) = none ∧
    validityScore 3 parse (draws.take 3) = some (1 / 3) ∧
    uniquenessScore 3 parse (draws.take 4) = none ∧
    uniquenessScore 3 parse (draws.take 5) = some (2 / 3) ∧
    noveltyScore 3 parse ref (draws.take 5) = none ∧
    noveltyScore 3 parse ref (draws.take 6) = some (2 / 3) ∧
    uniquenessScore 3 parse draws = some (2 / 3) ∧
    uniquenessFraction (draws.filterMap parse) = 3 / 4 := by decide +kernel

-- Stop at the second distinct identity, not at the last occurrence of the first identity.
private theorem first_occurrence : noveltyScore 2 parse {"C"} ["O", "N", "C", "[OH2]"] = some 1 ∧
    noveltyScore 2 parse {"C"} ["C", "N", "O", "[OH2]"] = some (1 / 2) := by decide +kernel

private theorem enlarged_reference_score : noveltyScore 3 parse ref batch = some (2 / 3) ∧
    noveltyScore 3 parse {"C", "N"} batch = some (1 / 3) := by decide +kernel

-- Matching the reference gives no novelty. Validity and uniqueness can both be perfect.
private theorem reference_only : validityScore 3 parse ["O", "C", "N"] = some 1 ∧
    uniquenessScore 3 parse ["O", "C", "N"] = some 1 ∧
    noveltyScore 3 parse {"O", "C", "N"} ["O", "C", "N"] = some 0 := by decide +kernel

private theorem all_scores_one : validityScore 2 parse ["C", "O"] = some 1 ∧
    uniquenessScore 2 parse ["C", "O"] = some 1 ∧
    noveltyScore 2 parse {"N"} ["C", "O"] = some 1 := by decide +kernel

-- Separate completed experiments cannot be multiplied as if they used one batch: the first
-- run has one distinct valid molecule per two draws, although the other two runs score one.
private theorem separate_run_counterexample : validityScore 2 parse ["O", "[OH2]"] = some 1 ∧
    uniquenessScore 2 parse ["O", "C"] = some 1 ∧ noveltyScore 2 parse ref ["O", "N"] = some 1 ∧
    uniquenessFraction (["O", "[OH2]"].filterMap parse) = 1 / 2 := by decide +kernel

-- A repeated molecule attains the lower bound for uniqueness. It is outside the reference,
-- but a novelty run with quota two never finishes on this constant stream.
private theorem repeated_identity : uniquenessScore 3 parse ["O", "[OH2]", "O"] = some (1 / 3) ∧
    noveltyScore 1 parse ref ["O", "[OH2]", "O"] = some 1 ∧
    noveltyScore 2 parse ref ["O", "[OH2]", "O"] = none := by decide +kernel

private theorem short_and_invalid : validityScore 2 parse ["?"] = none ∧
    validityScore 2 parse ["?", "?"] = some 0 ∧ uniquenessScore 2 parse ["?", "O"] = none ∧
    noveltyScore 2 parse ref ["?", "O"] = none := by decide +kernel

private theorem empty_and_zero_quota : validityScore 0 parse batch = none ∧
    uniquenessScore 0 parse batch = none ∧ noveltyScore 0 parse ref batch = none ∧
    validityFraction parse [] = 0 ∧ uniquenessFraction ([] : List String) = 0 ∧
    noveltyFraction ref ∅ = 0 := by decide +kernel

-- The coordinates of two fair coins give four outcomes and need no infinite stream of draws.
open MeasureTheory ProbabilityTheory in
private theorem two_fair_coins :
    let fair : Measure (Fin 2) := (2 : ENNReal)⁻¹ • Measure.count
    (2 : ENNReal)⁻¹ ≤ Measure.pi (fun _ : Fin 2 ↦ fair) {ω : Fin 2 → Fin 2 |
      ∃ q < (1 : ℚ), uniquenessScore 2 some (List.ofFn ω) = some q} := by
  intro fair
  let _ : IsProbabilityMeasure fair := ⟨by
    simp [fair, Measure.count_univ, smul_eq_mul, ENNReal.inv_mul_cancel]⟩
  let P : Fin 2 → Measure (Fin 2) := fun _ ↦ fair
  let X (i : Fin 2) (ω : Fin 2 → Fin 2) := ω i
  have hX (i : Fin 2) : Measurable (X i) := measurable_pi_apply i
  have hi : iIndepFun X (Measure.pi P) := iIndepFun_pi (μ := P) (X := fun _ ↦ id)
    (fun _ ↦ measurable_id.aemeasurable)
  have hu (i m : Fin 2) : Measure.pi P (X i ⁻¹' {m}) = (Fintype.card (Fin 2) : ENNReal)⁻¹ := by
    calc Measure.pi P (X i ⁻¹' {m}) = P i {m} := (measurePreserving_eval P i).measure_preimage
            (measurableSet_singleton m).nullMeasurableSet
         _ = _ := by simp [P, fair, smul_eq_mul]
  simpa only [Fintype.card_fin, Nat.cast_ofNat, X, P] using
    prob_uniquenessScore_lt_one_uniform (N := 2) (by decide) hX hi hu

end Domains.Chemistry.Cheminformatics.DistributionLearningScores
