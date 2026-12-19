/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ThreeScaleBlockDriftSeparation
import Mathlib.Tactic

open Finset InformationTheory

-- Three scaled squared differences 5, 18 and 47 identify all three components.
example (a b c : ℝ) :
    let Z := fun (m : ℕ) => (m:ℝ)*(a*(m:ℝ)^2+2*c/m+
      b*((∑ j ∈ range m,((j+1:ℝ)/m)^2)+∑ j ∈ range m,((j:ℝ)/m)^2))
    Z 1=5 → Z 2=18 → Z 3=47 → a=1 ∧ b=3 ∧ c=1/2 := by
  intro Z e f g
  have h := ((three_scale_block_drift_separation.2.2 5 18 47).1 a b c).mp ⟨e,f,g⟩
  norm_num at h; exact h
