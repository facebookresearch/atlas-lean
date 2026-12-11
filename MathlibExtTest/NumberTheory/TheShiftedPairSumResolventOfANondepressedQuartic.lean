/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.TheShiftedPairSumResolventOfANondepressedQuartic

open MetaMathlibExt Polynomial

example {K : Type*} [Field K] [CharZero K] (a b c d : K)
    (h : (X - C a) * (X - C b) * (X - C c) * (X - C d) =
      X ^ 4 + 2 * X ^ 3 - 6 * X ^ 2 - 2 * X + 1) :
    {x : K | minpoly ℚ x = X ^ 4 - 4 * X ^ 3 - 4 * X ^ 2 + 16 * X - 4}.ncard = 4 :=
  (the_shifted_pair_sum_resolvent_of_a_nondepressed_quartic a b c d h).2.2.2.2.2.2.1
