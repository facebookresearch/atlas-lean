/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ShortLeadPromotionWindows
import Mathlib.Tactic

-- Rate ratio two. Compute the two directed short-lead contributions
-- separately from conditional residual survival. Unknown partial
-- promotion lets two speeds agree at width one, not at width two.
example :
    let winner := fun (z w : ℚ) (n : ℕ) => (2/3)*(1-w*(1-z^n))+(1/3)*w*(1-z^(2*n))
    winner (1/2) (1/2) 1=winner (1/4) (2/9) 1 ∧
      winner (1/2) (1/2) 2<winner (1/4) (2/9) 2 := by norm_num
