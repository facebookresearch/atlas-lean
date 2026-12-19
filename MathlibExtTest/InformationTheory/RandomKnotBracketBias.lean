/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.RandomKnotBracketBias
import Mathlib.Tactic

open MeasureTheory InformationTheory

-- One uniform knot and target one quarter: midpoint bias is 1/8 and the
-- product of the two bracket gaps has expectation 3/32.
example : let L := ∫ u in (0:ℝ)..(1/4),1-u
    let R := ∫ v in (0:ℝ)..(3/4),1-v
    let J := ∫ u in (0:ℝ)..(1/4),∫ v in (0:ℝ)..(3/4),1-u-v
    (R-L)/2=1/8 ∧ J=3/32 := by
  intro L R J
  have h := random_knot_bracket_bias 1 (1/4) (by constructor <;> norm_num)
  constructor
  · convert h.1 using 1 <;> norm_num [L,R]
  · convert h.2.2.1 using 1 <;> norm_num [J]
