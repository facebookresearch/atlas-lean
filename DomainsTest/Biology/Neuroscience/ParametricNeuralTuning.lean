/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Neuroscience.ParametricNeuralTuning
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Tests of the parametric neural tuning models

Deterministic rate response laws, which put all their mass on the vector of tuning values, are
compatible with any tuning curves. With them, the construction gives two neurons with Gaussian
tuning on the whole line, and two neurons with cosine tuning on the circle with baseline `2`,
modulation `1` and preferred directions `0` and `π`. Each returned model keeps its response law,
and the cosine curves are positive at every angle.
-/

namespace DomainsTest.Biology.Neuroscience.ParametricNeuralTuning

open MeasureTheory WantedExt.Biology.ParametricNeuralTuningWanted

/-- The deterministic rate response law of tuning curves `f`: under stimulus `s` the rate
vector is `f s` with probability one. -/
noncomputable def diracRateLaw {S : Type*} {N : ℕ} (f : S → Fin N → ℝ) :
    RateResponseLaw S N f where
  law s := Measure.dirac (f s)
  probability _ := inferInstance
  integrable s i := integrable_dirac (by simp)
  mean s i := by rw [integral_dirac]

/-- Two Gaussian neurons on `ℝ¹` and two cosine neurons on the circle, with deterministic rate
response laws. -/
noncomputable def models :=
  parametric_neural_tuning_models 1 2 le_rfl one_le_two Set.univ isOpen_univ 1 one_pos
    1 1 one_pos one_pos 0 2 1 two_pos one_pos one_lt_two ![0, Real.pi]
    (fun i => by
      fin_cases i
      · exact ⟨le_rfl, by positivity⟩
      · exact ⟨Real.pi_pos.le, by simp [Real.pi_pos]⟩)
    (Sum.inr (diracRateLaw _)) (Sum.inr (diracRateLaw _))

/-- The Gaussian model keeps the supplied response law. -/
example : models.1.1.response = Sum.inr (diracRateLaw _) := models.1.2

/-- The cosine model keeps the supplied response law. -/
example : models.2.1.response = Sum.inr (diracRateLaw _) := models.2.2

/-- The cosine curve of the neuron preferring `π` is positive at every angle, although its
modulation reaches `-1`. -/
example (x : Real.Angle) : 0 < cosineTuning 2 2 1 ![0, Real.pi] x 1 :=
  models.2.1.positive x 1

end DomainsTest.Biology.Neuroscience.ParametricNeuralTuning
