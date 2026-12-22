/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.EulerExponentsOfEisensteinWeightFourThroughSeventyTwo
meta import MathlibExt.NumberTheory.EulerExponentsOfEisensteinWeightFourThroughSeventyTwo

#print axioms MetaMathlibExt.the_first_seventy_two_euler_exponents_of_the_weight_four_eisenstein_series

open MetaMathlibExt.OnoEulerExponents

-- The first two Euler exponents, and the zero entry past the table.
#guard exponents 0 == -240
#guard exponents 1 == 26760
#guard exponents 72 == 0
