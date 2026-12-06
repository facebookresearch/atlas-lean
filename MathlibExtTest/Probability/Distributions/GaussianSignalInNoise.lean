/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Distributions.GaussianSignalInNoise

/-! # Tests for the conditional mean of a Gaussian signal observed in Gaussian noise

On `ℝ × ℝ` with independent coordinates `X ~ N(0, 1)` and `Z ~ N(0, 1)`, the conditional mean of
`X` given `X + Z` is `(X + Z) / 2`, and given `3 - 2 X + Z` it is `-2 / 5 (3 - 2 X + Z - 3)`. -/

open MetaMathlibExt MeasureTheory ProbabilityTheory

namespace MetaMathlibExt.GaussianSignalInNoiseTest

-- Two independent standard normal coordinates.
private noncomputable abbrev P : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)

private theorem indep : IndepFun (fun ω : ℝ × ℝ => ω.1) (fun ω : ℝ × ℝ => ω.2) P :=
  indepFun_prod (X := id) (Y := id) measurable_id measurable_id

private theorem law_fst : P.map (fun ω : ℝ × ℝ => ω.1) = gaussianReal 0 1 := by
  rw [show (fun ω : ℝ × ℝ => ω.1) = Prod.fst from rfl, Measure.map_fst_prod, measure_univ,
    one_smul]

private theorem law_snd : P.map (fun ω : ℝ × ℝ => ω.2) = gaussianReal 0 1 := by
  rw [show (fun ω : ℝ × ℝ => ω.2) = Prod.snd from rfl, Measure.map_snd_prod, measure_univ,
    one_smul]

-- The signal `X` seen through `X + Z`: the gain is `1 / 2`.
example : P[fun ω => ω.1 | MeasurableSpace.comap (fun ω : ℝ × ℝ => 0 + 1 * ω.1 + ω.2) inferInstance]
    =ᵐ[P] fun ω => (ω.1 + ω.2) / 2 := by
  filter_upwards [condExp_ae_eq_of_affine_add_gaussianReal measurable_fst measurable_snd indep
    one_ne_zero law_fst law_snd 0 1] with ω hω
  rw [hω]
  norm_num
  ring

-- A negative gain and an offset: through `3 - 2 X + Z`, the gain is `-2 / 5`.
example : P[fun ω => ω.1 |
      MeasurableSpace.comap (fun ω : ℝ × ℝ => 3 + -2 * ω.1 + ω.2) inferInstance]
    =ᵐ[P] fun ω => -2 / 5 * (-2 * ω.1 + ω.2) := by
  filter_upwards [condExp_ae_eq_of_affine_add_gaussianReal measurable_fst measurable_snd indep
    one_ne_zero law_fst law_snd 3 (-2)] with ω hω
  rw [hω]
  norm_num
  ring

end MetaMathlibExt.GaussianSignalInNoiseTest
