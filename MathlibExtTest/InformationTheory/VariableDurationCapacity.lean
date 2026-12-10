/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.VariableDurationCapacity

open InformationTheory Real

-- A binary alphabet of unit-duration symbols has normalizing root exactly one.
example : ∃ b : ℝ, b = 1 ∧ (∑ _ : Bool, (2:ℝ)^(-b * 1)) = 1 := by
  obtain ⟨b, _, hn, h, _⟩ := variable_duration_capacity (fun _ : Bool => (1:ℝ)) (by simp)
  refine ⟨b, (h 1 ?_).symm, hn⟩
  norm_num [Real.rpow_neg_one]
