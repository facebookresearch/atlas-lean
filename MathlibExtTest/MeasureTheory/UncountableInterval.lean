/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.UncountableInterval

/-!
# Tests for the uncountability of intervals

The open interval `(0, 1)` and the half-line `[0, ∞)` are uncountable.
-/

namespace MathlibExtTest.MeasureTheory.UncountableInterval

open MetaMathlibExt

example : ¬ (Set.Ioo (0 : ℝ) 1).Countable :=
  not_countable_of_ordConnected_of_ne Set.ordConnected_Ioo
    (a := 1 / 3) (b := 2 / 3) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)

example : ¬ (Set.Ici (0 : ℝ)).Countable :=
  not_countable_of_ordConnected_of_ne Set.ordConnected_Ici
    (a := 0) (b := 1) (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr zero_le_one) zero_ne_one

end MathlibExtTest.MeasureTheory.UncountableInterval
