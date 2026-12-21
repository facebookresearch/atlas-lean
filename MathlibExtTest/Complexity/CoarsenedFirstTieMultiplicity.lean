/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.CoarsenedFirstTieMultiplicity
import Mathlib.Tactic

-- Genuine single-tick and paired-tick probabilities for two different
-- heterogeneous triples. No bin labels or clock names are used.
example :
    let ratios := fun a b c : ℚ =>
      ((a*(1-b)*(1-c)+(1-a)*b*(1-c)+(1-a)*(1-b)*c)/(a*b*c),
        ((1-a)*b*c+a*(1-b)*c+a*b*(1-c))/(a*b*c))
    let d := fun x : ℚ => 1-(1-x)^2
    ratios (1/2) (1/3) (1/4)=ratios (7/16) (7/18) (7/29) ∧
      (ratios (d (1/2)) (d (1/3)) (d (1/4))).2≠
        (ratios (d (7/16)) (d (7/18)) (d (7/29))).2 := by norm_num
