/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.FixedBaseTestsForEightLucasFamilyCandidates

import Mathlib

example : Nat.Prime 13 := by
  have h := (MetaMathlibExt.fixed_base_tests_for_eight_lucas_family_candidates 0).2.2.2.1
  exact h.mpr (by decide)
