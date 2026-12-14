/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ProuhetDigitPartition

open Finset

-- The two binary classes below sixteen have equal sums of cubes.
example : (∑ n ∈ (range 16).filter (fun n ↦ ((Nat.digits 2 n).sum : ZMod 2) = 0), n^3) =
    ∑ n ∈ (range 16).filter (fun n ↦ ((Nat.digits 2 n).sum : ZMod 2) = 1), n^3 :=
  Nat.prouhet_digit_sum_equal_powers (b := 2) (by decide) 4 3 (by decide) 0 1

#print axioms Nat.prouhet_digit_sum_equal_powers
