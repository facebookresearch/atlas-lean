/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.LucasDivisorIndexCriteria

open MetaMathlibExt

-- At the same target index, the two sequences impose opposite parity conditions.
example : lucasNumber 5 ∣ Nat.fib 20 := (lucasNumber_dvd_fib_iff (by decide : 2 ≤ 5) 20).mpr
  (by decide)

example : ¬lucasNumber 5 ∣ lucasNumber 20 := fun h ↦
  (by decide : ¬(5 ∣ 20 ∧ Odd (20 / 5))) ((lucasNumber_dvd_lucasNumber_iff (by decide) 20).mp h)

example : lucasNumber 5 ∣ lucasNumber 15 :=
  (lucasNumber_dvd_lucasNumber_iff (by decide) 15).mpr (by decide)
