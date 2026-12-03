/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.StirlingLuckyMidpoint
import Mathlib.Data.Fin.VecNotation

open MetaMathlibExt

-- For n = 3 the additional first-preference hypothesis matters: the midpoint can
-- prefer 1 instead of 3, and a later car can also be lucky.
example : stirlingLuckySet (n := 3) ![3, 3, 1, 2, 2, 1] = {1, 3, 4} := by decide +kernel

-- At the same odd order, with first preference 1, only cars 1 and 3 are lucky.
example : stirlingLuckySet (n := 3) ![1, 1, 3, 3, 2, 2] = {1, 3} := by decide +kernel

-- The even-order example has midpoint preference 2 and exactly two lucky cars.
example : stirlingLuckySet (n := 2) ![1, 2, 2, 1] = {1, 2} := stirlingLuckySet_small.2
