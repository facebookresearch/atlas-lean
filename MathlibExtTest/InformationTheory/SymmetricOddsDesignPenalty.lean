/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.SymmetricOddsDesignPenalty
import Mathlib.Tactic

open Set InformationTheory

-- With treatment odds four times baseline and baseline between 1/4 and one,
-- the balanced design has scaled variance at most 41/2 everywhere.
example (x : ℝ) (hx : x∈Icc (1/4:ℝ) 1) :
    (2+4*x+1/(4*x))/(1/2)+(2+x+1/x)/(1/2)≤41/2 := by
  have h := ((symmetric_odds_design_penalty 2 2 (by norm_num) (by norm_num)).2 (1/2)
    (by constructor <;> norm_num)).1 x (by convert hx using 1; norm_num)
  convert h using 1 <;> norm_num
