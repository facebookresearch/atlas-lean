/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.RareMiddleArrivalBands
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

-- Sum the two order probabilities that place the named label in the middle. The
-- same frequency occurs on opposite sides of one half with all six rates positive.
example :
    let read := fun (a b c : ℚ) => b*(a/(a+c))+c*(a/(a+b))
    read (2/3) (1/9) (2/9)=23/84 ∧ read (1/14) (1/7) (11/14)=23/84 ∧
      (1/14:ℚ)<1/2 ∧ (1/2:ℚ)<2/3 := by
  intro read; norm_num [read]
