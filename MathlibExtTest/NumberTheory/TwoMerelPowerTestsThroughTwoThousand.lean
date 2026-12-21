/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.TwoMerelPowerTestsThroughTwoThousand
meta import MathlibExt.NumberTheory.TwoMerelPowerTestsThroughTwoThousand

open MetaMathlibExt.PersiflageMerel

-- At $N=11$, $p=5$: $m=2$ and $M_1=2!\cdot(4!)^2(6!)^3(8!)^4=2\cdot4\cdot4\cdot9\equiv2$.
#guard invariant 5 11 1 == 2
-- The example of the source at $N=337$, $p=7$.
#guard invariant 7 337 1 == 29 && invariant 7 337 3 == 105
#guard counts (fun i : Fin 3 => ![true, false, true] i) (fun i => ![true, true, false] i)
  true true == 1
#guard counts (fun i : Fin 3 => ![true, false, true] i) (fun i => ![true, true, false] i)
  false true == 1

#print axioms MetaMathlibExt.fifth_and_seventh_power_tests_for_merel_invariants_through_two_thousand
