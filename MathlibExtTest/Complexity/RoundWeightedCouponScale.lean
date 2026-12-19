/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.RoundWeightedCouponScale
import Mathlib.Tactic

-- Condition on each subset containing the distinguished label, then
-- split its winning mass uniformly. A third label is not a dummy:
-- it changes both endpoint readings even after normalization.
example :
    let win := fun p q r : ℚ => p*((1-q)*(1-r)+(q*(1-r)+(1-q)*r)/2+q*r/3)
    let odds := fun p q r : ℚ => (win p q r)/(win q p r)/(p/q)
    odds (1/2) (1/4) (1/8)<odds (3/4) (3/8) (3/16) ∧
      odds (1/2) (1/4) (1/8)≠odds (1/2) (1/4) 0 ∧
      odds (3/4) (3/8) (3/16)≠odds (3/4) (3/8) 0 := by norm_num
