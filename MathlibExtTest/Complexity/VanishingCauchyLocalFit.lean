/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.VanishingCauchyLocalFit
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

-- Three-percent contamination at distance 100 already gives the two sign
-- changes that isolate a misleading fit. With one-percent contamination,
-- the score at the near end of that same remote window is still positive.
example :
    let s := fun x : ℚ => x/(1+x^2)
    let score := fun (p x : ℚ) => (1-p)*s x+p*s (x-100)
    0<score (3/100) 50 ∧ score (3/100) 99<0 ∧ 0<score (3/100) 100 ∧ 0<score (1/100) 99 ∧
      score (2/100) 99<0 := by
  norm_num
