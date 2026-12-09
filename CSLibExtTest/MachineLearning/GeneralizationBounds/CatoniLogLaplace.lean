/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.GeneralizationBounds.CatoniLogLaplace

/-!
# Tests for Catoni's log-Laplace bound

Exercise `MathlibExt.Probability.PACBayes.catoni_pacBayes_logLaplace` at interior points,
at thresholds outside the unit interval, and for Boolean classification loss with sample
size ten and confidence parameter one tenth.
-/

@[expose] public section

open MeasureTheory Set InformationTheory
open scoped ENNReal
open MathlibExt.Probability.PACBayes

namespace MathlibExtTest.ComputerScience.CatoniLogLaplace

example :
    catoniPotential 2 (1 / 2) ≤ (catoniPotential 2 (1 / 4) + catoniPotential 2 (3 / 4)) / 2 ∧
    catoniPotential 2 (1 / 4) < catoniPotential 2 (3 / 4) ∧
    catoniPotential 2 (1 / 2) ≤ 1 / 2 ∧
    catoniPotential 2 (1 / 2) ∈ Icc 0 1 ∧
    catoniInverse 2 (1 / 2) ∈ Icc 0 1 ∧
    catoniInverse 2 (catoniPotential 2 (1 / 2)) = 1 / 2 ∧
    catoniPotential 2 (catoniInverse 2 (1 / 2)) = 1 / 2 ∧
    (catoniPotential 2 (1 / 2) ≤ -1 ↔ (1 : ℝ) / 2 ≤ catoniInverse 2 (-1)) ∧
    (catoniPotential 2 (1 / 2) ≤ 2 ↔ (1 : ℝ) / 2 ≤ catoniInverse 2 2) := by
  rcases catoni_pacBayes_logLaplace.{0, 0} (c := 2) (by norm_num) with
    ⟨hconv, hmono, hle, hmap, himap, hip, hpi, horder, _⟩
  refine ⟨?_, hmono (by norm_num) (by norm_num) (by norm_num), hle _ (by norm_num),
    hmap (by norm_num), himap (by norm_num), hip _ (by norm_num), hpi _ (by norm_num),
    horder _ (by norm_num) (-1), horder _ (by norm_num) 2⟩
  have h := hconv.2 (show (1 : ℝ) / 4 ∈ Icc 0 1 by norm_num)
    (show (3 : ℝ) / 4 ∈ Icc 0 1 by norm_num)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (1 : ℝ) / 2 + 1 / 2 = 1 by norm_num)
  norm_num [smul_eq_mul] at h
  linarith

example (P D : Measure Bool) [IsProbabilityMeasure P] [IsProbabilityMeasure D] :
    (Measure.pi fun _ : Fin 10 => D)
      {S | ¬ ∀ Q : Measure Bool, IsProbabilityMeasure Q → klDiv Q P ≠ ⊤ →
        let populationRisk := ∫ θ, (∫ z, (if θ = z then (0 : ℝ) else 1) ∂D) ∂Q
        let empiricalRisk := ∫ θ, ((10 : ℝ)⁻¹ * ∑ i, (if θ = S i then (0 : ℝ) else 1)) ∂Q
        let complexity := (klDiv Q P).toReal + Real.log (1 / (1 / 10))
        catoniPotential 2 populationRisk ≤ empiricalRisk + complexity / (2 * 10) ∧
        populationRisk ≤ catoniInverse 2 (empiricalRisk + complexity / (2 * 10)) ∧
        populationRisk ≤ 2 / (1 - Real.exp (-2)) * empiricalRisk +
          complexity / (10 * (1 - Real.exp (-2)))} ≤ ENNReal.ofReal (1 / 10) ∧
    (Measure.pi fun _ : Fin 10 => D)
      {S | ¬ ∀ Q : Measure Bool, IsProbabilityMeasure Q → klDiv Q P ≠ ⊤ →
        (∫ θ, ((10 : ℝ)⁻¹ * ∑ i, (if θ = S i then (0 : ℝ) else 1)) ∂Q) = 0 →
        (∫ θ, (∫ z, (if θ = z then (0 : ℝ) else 1) ∂D) ∂Q) ≤
          ((klDiv Q P).toReal + Real.log (1 / (1 / 10))) / 10} ≤ ENNReal.ofReal (1 / 10) := by
  have h := (catoni_pacBayes_logLaplace.{0, 0} (c := 2) (by norm_num)).2.2.2.2.2.2.2.2
    Bool Bool P D (fun θ z => if θ = z then (0 : ℝ) else 1)
    (measurable_of_countable _) (fun θ z => by split_ifs <;> norm_num)
    10 (by norm_num) (1 / 10) (by norm_num)
  exact h

end MathlibExtTest.ComputerScience.CatoniLogLaplace
