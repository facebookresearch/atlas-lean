/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.DyadicIndexDepthsInDedekindsCubic
meta import MathlibExt.NumberTheory.DyadicIndexDepthsInDedekindsCubic

#print axioms MetaMathlibExt.dyadic_index_depths_in_dedekinds_nonmonogenic_cubic_order

open MetaMathlibExt.DedekindDepth

-- alpha squared is 2 beta minus alpha.
#guard List.ofFn (times ![0, 1, 0] ![0, 1, 0]) = [0, -1, 2]
#guard List.ofFn (power ![0, 1, 0] 2) = [0, -1, 2]
#guard modulus 5 = 64
#guard depth 2 0 1 = 2
-- Modulo 2 the three pairs (0,1), (1,0), (1,1) all have depth 2.
#guard number 0 1 = 3
-- Modulo 64 the extreme depths.
#guard number 5 1 = 1536
#guard number 5 6 = 96
