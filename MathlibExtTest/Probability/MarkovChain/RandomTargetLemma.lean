/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.MarkovChain.RandomTargetLemma

/-! # Tests for the random target lemma -/

open MeasureTheory ProbabilityTheory
open MathlibExt.Probability.MarkovChainConstruction
open MathlibExt.Probability.FiniteMarkovChain

private noncomputable abbrev meanHit {M : ℕ} (P : StochasticMatrix M) (a y : Fin (M + 1)) :=
  ∫⁻ ω, ENat.toENNReal (hittingAfter (fun n (ω : ℕ → Fin (M + 1)) ↦ ω n) {y} 0 ω)
      ∂markovChainMeasure (finiteChainKernel P) (Measure.dirac a)

-- An initial visit counts even when the chain is not irreducible.
private lemma initial_visit {M : ℕ} (P : StochasticMatrix M) (a : Fin (M + 1)) :
    meanHit P a a = 0 := by
  have h := ae_eval_zero_markovChainMeasure P a
  unfold meanHit
  refine (lintegral_congr_ae ?_).trans lintegral_zero
  filter_upwards [h] with ω hω
  have hit : hittingAfter (fun n (ω : ℕ → Fin (M + 1)) ↦ ω n) {a} 0 ω = 0 := by
    exact le_antisymm (hittingAfter_le_of_mem (i := 0) le_rfl (by simpa using hω)) zero_le
  rw [hit]
  exact ENat.toENNReal_zero

-- On two states the zero diagonal leaves only the two cross-hitting times.
example (P : StochasticMatrix 1) (hP : P.IsIrreducible) (π : StochasticMatrix.Distribution 1)
    (hπ : P.IsStationary π) :
    ENNReal.ofReal (π.val 1) * meanHit P 0 1 = ENNReal.ofReal (π.val 0) * meanHit P 1 0 := by
  have h := P.random_target_lemma hP π hπ 0 1
  change (∑ y : Fin 2, ENNReal.ofReal (π.val y) * meanHit P 0 y) =
    ∑ y : Fin 2, ENNReal.ofReal (π.val y) * meanHit P 1 y at h
  simpa only [Fin.sum_univ_two, initial_visit, mul_zero, zero_add, add_zero] using h
