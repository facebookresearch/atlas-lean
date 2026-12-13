/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.FiniteOddsPeakCalibration
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

-- The two channels have the same maximal fourfold-input odds ratio, yet that
-- peak occurs at different input odds. The peak location cannot be discarded.
example :
    let out := fun (a b x : ℚ) =>
      let p := x/(1+x); let y := (1-p)*a+p*b; y/(1-y)
    let R := fun a b x => out a b (4*x)/out a b x
    R (1/5) (4/5) (1/2)=9/4 ∧ R (7/15) (14/15) 1=9/4 ∧
      R (7/15) (14/15) (1/2)<9/4 ∧ R (1/5) (4/5) 1<9/4 := by
  intro out R; norm_num [R,out]
