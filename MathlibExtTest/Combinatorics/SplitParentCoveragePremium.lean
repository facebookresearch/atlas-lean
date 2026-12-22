/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SplitParentCoveragePremium
import Mathlib.Tactic

/-! # Splitting an activation across residual neighborhood loads

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §4.1.1, distinct neighbors, pp. 81–82; §2.3.1, independent trials, pp. 24–25. Vadhan counts distinct neighbors of a set. The random split of a shared parent and its coverage-score premium are proved here. -/

namespace SplitParentCoveragePremiumTest
open MathlibExt.Combinatorics.SplitParentCoveragePremium
example : (scores (1/2) 1 2 3 (fun t ↦ t^2)).1-(scores (1/2) 1 2 3 (fun t ↦ t^2)).2=3 := by
  norm_num [scores]
end SplitParentCoveragePremiumTest
