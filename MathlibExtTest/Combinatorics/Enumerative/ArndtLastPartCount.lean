/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.ArndtLastPart
import Mathlib.Tactic.NormNum

/-! # Boundary checks for the Arndt last-part formula -/

open MetaMathlibExt

-- Table 2: below the minimum weight, no composition has this last part.
example : arndtLastPartCount 2 3 = 0 := by
  simpa using arndtLastPartCount_eq 2 3 (by decide) (by decide)

-- At n = m, the terminal singleton is the whole composition.
example : arndtLastPartCount 3 3 = 1 := by
  simpa using arndtLastPartCount_eq 3 3 (by decide) (by decide)

-- The second contribution is zero at n = 2m and one at n = 2m + 1.
example : arndtLastPartCount 6 3 = 1 := by
  have h := arndtLastPartCount_eq 6 3 (by decide) (by decide)
  norm_num [Nat.fib] at h
  exact h

example : arndtLastPartCount 7 3 = 2 := by
  have h := arndtLastPartCount_eq 7 3 (by decide) (by decide)
  norm_num [Nat.fib] at h
  exact h
