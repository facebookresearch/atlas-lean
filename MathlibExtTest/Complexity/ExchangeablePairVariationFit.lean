/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ExchangeablePairVariationFit
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

-- The product of the observed marginals is not a closest product. Check the actual
-- four-cell absolute discrepancies at the marginal fit and at the dominant-cell optimum.
example :
    let loss := fun (x y : ℚ) => (|9/16-x*y|+|4/16-(1-x)*(1-y)|+
      |3/32-x*(1-y)|+|3/32-(1-x)*y|)/2
    loss (3/4) (3/4)=3/16 ∧ loss (21/32) (21/32)>3/16 ∧ loss (1/2) (1/2)>3/16 := by
  intro loss; norm_num [loss]
