/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ConsecutivePrimeGapsFromEmptyWindowsThrough31469

import Mathlib

open Finset

example : ((Icc 2 31469).filter (fun a : ℕ ↦
    a + 71 ≤ 31469 + 1 ∧ ∀ i ∈ range 71, ¬(a + i).Prime)).card = 1 := by
  exact MetaMathlibExt.consecutive_prime_gaps_from_empty_windows_through_31469.2.2.2.2.2.2 10
