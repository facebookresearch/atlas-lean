/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.PairedClockSpanMedianCalibration
import Mathlib.Tactic

open InformationTheory Real

-- At spans one and four these medians are separated by 3/2. Uniqueness
-- forces equal forward and reverse rates and an instrument offset of 9/2.
example (k c : ℝ) : let M := fun a w : ℝ => if a=0 then w/2 else log ((1+exp (a*w))/2)/a
    c+M k 1=5 → c+M k 4=13/2 → k=0 ∧ c=9/2 := by
  intro M x y
  have z := (paired_clock_span_median_calibration 1 4 5 (13/2) (by norm_num) (by norm_num)).mpr
    (by norm_num)
  have eq : (k,c)=((0,9/2) : ℝ × ℝ) := z.unique ⟨x,y⟩ (by norm_num)
  exact ⟨congrArg Prod.fst eq,congrArg Prod.snd eq⟩
