/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ThreeRationalFibresOfTheSecondModularPolynomial
meta import MathlibExt.NumberTheory.ThreeRationalFibresOfTheSecondModularPolynomial

open MetaMathlibExt.ZagierPhiTwo

-- Neighbors of 7 modulo 53, and the component of 11 there: least vertex 5, size 10, diameter 4.
#guard (ns 0 7).map (·.val) == [1, 17, 35]
#guard least 0 11 == 5
#guard size 0 11 == 10
#guard diameter 0 11 == 4
-- One step from 7 to its neighbor 1; 0 and 1 lie in different components.
#guard reachDist 0 7 1 == 1
#guard 8 ≤ reachDist 0 0 1
-- The table constants for the prime 53.
#guard degreeCounts 0 0 == 18
#guard loops 0 == [17, 32, 50]
#guard maxDiam 0 == 4 && uniqueRoot 0 == 5

#print axioms MetaMathlibExt.three_finite_graphs_of_the_second_modular_polynomial
