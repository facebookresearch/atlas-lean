/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ReciprocalDyadicSeventhCyclotomicCubics

open MetaMathlibExt PadicInt

example : ∃ u v : ℤ_[2], toZModPow 10 u = 90 ∧ toZModPow 10 v = 933 ∧ u + v = -1 := by
  obtain ⟨u, v, _, hv, _, _, h, k, _⟩ :=
    the_two_reciprocal_dyadic_cubic_factors_of_the_seventh_cyclotomic_polynomial
  exact ⟨u, v, h, k, by rw [hv, add_sub_cancel]⟩
