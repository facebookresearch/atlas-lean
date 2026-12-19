/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.SymmetricArcMeanSplitting
import Mathlib.Tactic

open InformationTheory

-- At the transition all three signed centers (zero and symmetric nonzero points)
-- tie, and there are no intermediate minimizers.
example (x : ℝ) (hx : x∈Set.Icc (0:ℝ) 1) :
    x^2-3*((max (x-1/4) 0)^2-(max (x-1/2) 0)^2)=0 ↔ x=0 ∨ x=3/4 := by
  have z := ((symmetric_arc_mean_splitting (1/2) (3/4) (3/4) (by norm_num) (by norm_num)
    (by constructor <;> norm_num)).2.1 x hx).2
  convert z using 1 <;> norm_num
