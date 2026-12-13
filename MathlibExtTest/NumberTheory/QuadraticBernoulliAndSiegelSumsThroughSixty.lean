/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.QuadraticBernoulliAndSiegelSumsThroughSixty

import Mathlib

example : ∃ i : Fin 18,
    ![5,8,12,13,17,21,24,28,29,33,37,40,41,44,53,56,57,60] i = (53 : ℕ) := by
  apply (MetaMathlibExt.quadratic_bernoulli_and_siegel_sums_through_sixty.1 53).mp
  exact ⟨by decide, by decide, Or.inl ⟨by decide, by decide +kernel⟩⟩
