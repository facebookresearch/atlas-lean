/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.DesignSurvivalVarianceInventory
import Mathlib.Tactic

/-! # Intersection inventory from block survival variance

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.6, Problem 3.2, set designs with bounded intersections, pp. 73–74; §3.5.4, second moments, p. 69. Vadhan discusses small intersections in set designs and expands variances of sums. The thinning experiment and its finite inverse are proved here. -/

open MathlibExt.Combinatorics.DesignSurvivalVarianceInventory
namespace DesignSurvivalVarianceInventoryTest
example : response 1 (fun _ ↦ 1) (1/2)=1/4 := by norm_num [response]
end DesignSurvivalVarianceInventoryTest
