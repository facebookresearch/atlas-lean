/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.RamanujanNagell

-- The largest solution occurs with either sign.
example : (-181 : ℤ) ^ 2 + 7 = 2 ^ 15 :=
  (Int.ramanujan_nagell_iff (-181) 15).mpr (by decide +kernel)

-- No exponent beyond fifteen can work, regardless of the proposed square root.
example (x : ℤ) (n : ℕ) (hn : 15 < n) : x ^ 2 + 7 ≠ 2 ^ n := by
  intro h
  have H := (Int.ramanujan_nagell_iff x n).mp h
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at H
  omega
