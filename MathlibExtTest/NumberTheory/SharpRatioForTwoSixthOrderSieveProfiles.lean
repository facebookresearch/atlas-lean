/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SharpRatioForTwoSixthOrderSieveProfiles

import Mathlib

example : ∃ u v : ℝ, (u ≠ 0 ∨ v ≠ 0) ∧
    (u^2/2520 + 2*u*v/6720 + v^2/15120) / (u^2/720 + 2*u*v/2520 + v^2/5040) > 1/3 := by
  obtain ⟨_, forms, _, _, test, gt⟩ := MetaMathlibExt.sharp_ratio_for_two_sixth_order_sieve_profiles
  obtain ⟨n, d⟩ := forms 2 13
  refine ⟨2, 13, Or.inl (by norm_num), ?_⟩
  linarith [n ▸ d ▸ test]
