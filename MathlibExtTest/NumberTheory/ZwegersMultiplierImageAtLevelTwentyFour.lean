/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ZwegersMultiplierImageAtLevelTwentyFour
meta import MathlibExt.NumberTheory.ZwegersMultiplierImageAtLevelTwentyFour

#print axioms MetaMathlibExt.the_finite_matrix_group_of_the_third_order_mock_theta_multipliers

open MetaMathlibExt.OnoMultipliers

-- The empty word and the first enumerated element are the identity; a scalar normalizes to it.
#guard word [] = one
#guard value 0 = one
#guard norm (diag 5 5 5) = one
#guard word [true, false] = times (gen true) (gen false)
-- The two generators sit at indices 757 and 770 and have orders 24 and 2.
#guard value 757 = gen true ∧ lengthOf 757 = 24
#guard value 770 = gen false ∧ lengthOf 770 = 2
#guard powM (gen false) 2 = one
