/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.DyadicLogarithmValuationPlateaux

open MetaMathlibExt Finset

example : padicValRat 2 (∑ k ∈ range 7, (2 : ℚ) ^ (k + 1) / (k + 1 : ℕ)) = 5 := by
  obtain ⟨t, ht, _, _, H, _, _⟩ :=
    the_exact_dyadic_logarithm_plateau_ending_before_each_power_of_two 3 (by decide)
  exact H 7 (by change 8 - t ≤ 7; omega) (by decide)
