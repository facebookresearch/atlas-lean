/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Omics.CopurificationSampling

/-! # Boundary tests for spectral-count sampling -/

open Domains.Biology.Omics.CopurificationSampling MeasureTheory ProbabilityTheory Filter
open scoped unitInterval Topology

private noncomputable def half : I := ⟨1 / 2, by constructor <;> norm_num⟩

-- An asymmetric p distinguishes 1 - (1-p)^n from 1 - p^n.
example : (observationProb (⟨1 / 3, by constructor <;> norm_num⟩ : I) 2 : ℝ) = 5 / 9 := by
  norm_num [observationProb]

-- Perfect spectra cannot rescue an empty cell, but one suffices in every positive-count cell.
example (n : ℕ) : observationProb 1 0 = 0 ∧ observationProb 1 (n + 1) = 1 := by
  constructor
  · simp
  · ext
    simp [observationProb]

example (n : ℕ) : observationProb 0 n = 0 := by
  ext
  simp [observationProb]

-- Counts one and two occur in a single prey row. Keeping only the first experiment has mass
-- (1/2)(1/4); thresholding all positive counts or sharing a uniform draw gives the wrong mass.
example : (matrixLaw half (fun c : Unit × Bool => if c.2 then 2 else 1)).real
    {fun c => !c.2} = 1 / 8 := by
  rw [matrixLaw_singleton, Fintype.prod_prod_type]
  norm_num [Fintype.prod_bool, half]

-- No rows: the empty binary matrix is the only possible outcome, with mass one.
example (p : I) (counts : Fin 0 × Bool → ℕ) (B : BinaryMatrix (Fin 0) Bool) :
    (matrixLaw p counts).real {B} = 1 := by
  rw [matrixLaw_singleton]
  simp

private abbrev Single := BinaryMatrix Unit Unit
private def countTwo : Unit × Unit → ℕ := fun _ => 2
private def signedScore (b : Single) : ℝ := if b ((), ()) then 1 else -2

-- For the two outcomes absent, present, clipping a signed score *before* averaging yields 1/2.
-- Clipping the raw mean afterwards would give zero; the raw scores themselves remain signed.
example : let B : ℕ → Single := fun t _ => decide (t = 1)
    ensembleScore signedScore B 2 = -(1 / 2) ∧
    ensembleScore (fun b => max 0 (signedScore b)) B 2 = 1 / 2 := by
  norm_num [ensembleScore, signedScore, Finset.sum_range_succ]

-- A second independently sampled matrix is not a copy of the first. With one two-spectrum cell,
-- the chance that *both* trials retain it is (3/4)², not 3/4.
example : (trialLaw half countTwo).real
    (Set.pi (↑({0, 1} : Finset ℕ)) fun _ => ({fun _ => true} : Set Single)) = 9 / 16 := by
  rw [measureReal_def, trialLaw, Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _),
    ENNReal.toReal_prod]
  change (∏ _t ∈ ({0, 1} : Finset ℕ), (matrixLaw half countTwo).real {fun _ => true}) = _
  rw [matrixLaw_singleton]
  norm_num [countTwo, half, Fintype.prod_prod_type]

-- Exact finite expectation on an asymmetric Bernoulli cell, without clipping.
private theorem mean_signed : (∫ b, signedScore b ∂matrixLaw half countTwo) = 1 / 4 := by
  have he := (cell_hasLaw half countTwo ((), ())).integral_comp
    (f := fun u : Bool => if u then (1 : ℝ) else -2) Measurable.of_discrete.aestronglyMeasurable
  change (∫ b, signedScore b ∂matrixLaw half countTwo) = _ at he
  rw [he, integral_bernoulliMeasure]
  norm_num [countTwo, observationProb, half]

example (T : ℕ) (hT : 0 < T) :
    (∫ B, ensembleScore signedScore B T ∂trialLaw half countTwo) = 1 / 4 :=
  (integral_ensembleScore half countTwo signedScore hT).trans mean_signed

-- The almost-sure limit is the same single-draw mean; it is neither the all-positive matrix's
-- score (1) nor a score forced on every finite sample.
example : ∀ᵐ B ∂trialLaw half countTwo,
    Tendsto (ensembleScore signedScore B) atTop (𝓝 (1 / 4)) := by
  simpa only [mean_signed] using ae_tendsto_ensembleScore half countTwo signedScore

-- The Hart approximation has no finite score at zero total or zero intensity.
example (x : ℕ) : Hart.poissonScore x 1 2 0 = none ∧ Hart.poissonScore x 0 2 3 = none := by
  simp [Hart.poissonScore]

-- With pair counts (2,3) and total 6, λ = 1. At x = 0 the strict upper tail excludes the
-- Poisson atom at zero: the inclusive tail would be one and its negative log would vanish.
example : Hart.poissonScore 0 2 3 6 = some (-Real.log (1 - Real.exp (-1))) := by
  have h : Set.Iic (0 : ℕ) = {0} := Set.Iic_bot
  norm_num [Hart.poissonScore, h, poissonMeasure_real_singleton]
