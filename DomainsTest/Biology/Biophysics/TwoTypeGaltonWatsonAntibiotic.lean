/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Biophysics.TwoTypeGaltonWatsonAntibiotic

/-!
# Two-type Galton–Watson antibiotic model regression checks

Checks the model data on a concrete law: death, survival and division with probabilities
`1/4`, `1/4` and `1/2`, Hill parameters `α = 4` and `β = 2`.
-/

namespace WantedExt.Biology.TwoTypeGaltonWatsonAntibioticWanted

open MeasureTheory ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (offspring : ℕ → ℕ → Ω → ℕ × ℕ)
  (hlaw : ∀ n i, HasLaw (offspring n i)
    (ENNReal.ofReal (1 / 4) • Measure.dirac (0, 1) +
      ENNReal.ofReal (1 / 4) • Measure.dirac (1, 0) +
      ENNReal.ofReal (1 / 2) • Measure.dirac (2, 0)) P)
  (hind : iIndepFun (fun j : ℕ × ℕ => offspring j.1 j.2) P)

include hlaw hind

-- The value is exposed: its offspring mean unfolds to `p₁ + 2 p₂` and its first generation sums
-- the live coordinates of the initial parent's offspring.
private theorem unfold_example (ω : Ω) :
    (two_type_galton_watson_antibiotic_model P 0 (1 / 4) (1 / 4) (1 / 2) le_rfl
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) offspring hlaw hind 1 le_rfl
      4 2 (by norm_num) (by norm_num)).offspringMean = 1 / 4 + 2 * (1 / 2) ∧
    ((two_type_galton_watson_antibiotic_model P 0 (1 / 4) (1 / 4) (1 / 2) le_rfl
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) offspring hlaw hind 1 le_rfl
      4 2 (by norm_num) (by norm_num)).population 1 ω).1 = (offspring 0 0 ω).1 := by
  simp [two_type_galton_watson_antibiotic_model]

-- The offspring mean is `1/4 + 2 · 1/2 = 5/4`, and every live coordinate has that mean.
private theorem mean_example (n i : ℕ) :
    (∫ ω, ((offspring n i ω).1 : ℝ) ∂P) = 5 / 4 := by
  rw [(two_type_galton_watson_antibiotic_model P 0 (1 / 4) (1 / 4) (1 / 2) le_rfl
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) offspring hlaw hind 1 le_rfl
    4 2 (by norm_num) (by norm_num)).mean_integral n i,
    (two_type_galton_watson_antibiotic_model P 0 (1 / 4) (1 / 4) (1 / 2) le_rfl
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) offspring hlaw hind 1 le_rfl
    4 2 (by norm_num) (by norm_num)).mean_eq]
  norm_num

-- Death has probability `1/4`.
private theorem death_probability_example (n i : ℕ) :
    P.real {ω | offspring n i ω = (0, 1)} = 1 / 4 :=
  ((two_type_galton_watson_antibiotic_model P 0 (1 / 4) (1 / 4) (1 / 2) le_rfl
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) offspring hlaw hind 1 le_rfl
    4 2 (by norm_num) (by norm_num)).offspring_probabilities n i).1

-- With `α = 4` and `β = 2` the minimal inhibitory concentration is `4 ^ (-(1/2)) = 1/2`, and the
-- response there is `2 / (1 + 4 · (1/2)²) = 1`.
private theorem mic_example :
    (two_type_galton_watson_antibiotic_model P 0 (1 / 4) (1 / 4) (1 / 2) le_rfl
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) offspring hlaw hind 1 le_rfl
      4 2 (by norm_num) (by norm_num)).mic = 1 / 2 := by
  rw [(two_type_galton_watson_antibiotic_model P 0 (1 / 4) (1 / 4) (1 / 2) le_rfl
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) offspring hlaw hind 1 le_rfl
    4 2 (by norm_num) (by norm_num)).mic_eq,
    show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
  norm_num

end WantedExt.Biology.TwoTypeGaltonWatsonAntibioticWanted
