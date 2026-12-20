/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SignedDurfeeCensusThroughTwentyFive
meta import MathlibExt.NumberTheory.SignedDurfeeCensusThroughTwentyFive

#print axioms MetaMathlibExt.a_signed_durfee_census_through_weight_twenty_five

namespace SignedDurfeeCensusThroughTwentyFiveTest
open MetaMathlibExt MetaMathlibExt.MurtySignedDurfee

#guard (parts 4 4).length == 5
#guard durfee [3, 2, 1] == 2
#guard conjugate [3, 1] == [2, 1, 1]
#guard tally 4 2 true == 1 && tally 4 2 false == 0
#guard fixed 4 2 == 1 && restricted 4 2 == 1
#guard fixed 9 3 == 1 && restricted 9 3 == 1

-- The theorem's census conjunct at weight 9 and Durfee size 3.
example : fixed 9 3 = restricted 9 3 :=
  (a_signed_durfee_census_through_weight_twenty_five.2.2.2.1 9 3).2

end SignedDurfeeCensusThroughTwentyFiveTest
