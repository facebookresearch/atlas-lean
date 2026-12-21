/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.CommonCyclicCMQuotientsThrough1024
meta import MathlibExt.NumberTheory.CommonCyclicCMQuotientsThrough1024

open MetaMathlibExt.GrossCyclicIdeals

-- Roots of $X^2-X+4$ modulo 4 are 0 and 1; roots of $X^2+5$ modulo 3 are 1 and 2.
#guard (solutions 0 4).card == 2
#guard solutions 1 3 == {1, 2}
#guard modN 281 == 282
-- At level 282 the counts are 4, 4, 8: all three orders occur and there are 128 triples.
#guard profile (fun j _ => ![4, 4, 8] j) 281 == 7
#guard total (fun j _ => ![4, 4, 8] j) 281 == 128
#guard profile (fun j _ => ![0, 3, 0] j) 0 == 2
-- The eight profile counts cover all 1024 levels.
#guard ((List.finRange 8).map amounts).sum == 1024

#print axioms MetaMathlibExt.common_cyclic_quotients_of_three_imaginary_quadratic_orders_through_1024
