/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SharpDivisorPairBoundForGenusTwoCoverCoefficients

import Mathlib

example : ∀ a b : ℕ, (6 : ℤ) ∣ (a : ℤ) * b * (a + b : ℤ) * (b - a : ℤ) ^ 2 := by
  intro a b
  exact MetaMathlibExt.sharp_divisor_pair_bound_for_genus_two_cover_coefficients.1 (a, b)
