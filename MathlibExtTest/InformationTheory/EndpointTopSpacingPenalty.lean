/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.EndpointTopSpacingPenalty
import Mathlib.Tactic

open MeasureTheory InformationTheory

-- For two observations, adding the full top spacing pays a variance penalty
-- of 1/24 relative to the maximum-only unbiased correction.
example : let E := fun (f : ℝ → ℝ → ℝ) => ∫ x in (0:ℝ)..1,2*x^1*
      (∫ y in (0:ℝ)..1,(2-1:ℝ)*y^0*f x y)
    let Q := fun c d : ℝ => E (fun x y => (x*(c+d*(1-y))-1)^2)
    Q 1 1-Q (3/2) 0=1/24 := by
  intro E Q
  have h := endpoint_top_spacing_penalty 0
  have e := h.2.2.1 1 1 h.2.2.2.2.1
  have u := h.2.2.1 (3/2) 0 ((h.2.1 _ _).mpr (by norm_num))
  have r : Q 1 1=(1:ℝ)/6 := by convert e.1 using 1 <;> norm_num [Q,E]
  have s : Q (3/2) 0=(1:ℝ)/8 := by convert u.1 using 1 <;> norm_num [Q,E]
  rw [r,s]; norm_num
