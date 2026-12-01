/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.AlexandrovGeometry.ModelTrigQuotient

/-!
# Tests for the quotient of the model cosine by the model sine
-/

@[expose] public section

open AlexandrovGeometry

namespace MathlibExtTest.Geometry.AlexandrovGeometry.ModelTrigQuotient

-- For `κ = -1`, `cs = cosh` is positive.
example (t : ℝ) : 0 < modelCos (-1) t :=
  modelCos_pos_of_nonpos (by norm_num) t

-- `sn_4 t = sin (2 t) / 2` is positive on `(0, π / 2)`.
example (t : ℝ) (ht : 0 < t) (ht' : t < Real.pi / 2) : 0 < modelSin 4 t := by
  have h4 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  exact modelSin_pos ht fun _ ↦ by rwa [h4]

-- For `κ = 0` the model Riccati solution `1 / t` solves `y' = -y ^ 2`.
example (t : ℝ) (ht : t ≠ 0) :
    HasDerivAt (fun t ↦ modelCos 0 t / modelSin 0 t) (-(t⁻¹) ^ 2 - 0) t := by
  have h := hasDerivAt_modelCos_div_modelSin (κ := 0) (t := t) (by rwa [modelSin_zero_left])
  rwa [modelCos_div_modelSin_zero_left] at h

-- For `κ = -1` the model Riccati solution is `coth`, and `coth t - 1 / t → 0` at `0⁺`.
example : Filter.Tendsto (fun t ↦ Real.cosh t / Real.sinh t - t⁻¹)
    (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  simpa [modelCos_div_modelSin_of_neg (neg_lt_zero.mpr one_pos)] using
    tendsto_modelCos_div_modelSin_sub_inv (-1)

-- For `κ = 1` the model Riccati solution is `cot`.
example (t : ℝ) : modelCos 1 t / modelSin 1 t = Real.cot t := by
  simp [modelCos_div_modelSin_of_pos one_pos]

end MathlibExtTest.Geometry.AlexandrovGeometry.ModelTrigQuotient
