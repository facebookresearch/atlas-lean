/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.KrullDimensionSupremumOfHeights
import Mathlib.RingTheory.KrullDimension.Field

/-!
# Tests for the Krull dimension as a supremum of heights

For a field both suprema are `0`. For the zero ring both suprema are `⊥`, unlike the suprema
taken in `ℕ∞`, which would be `0`.
-/

namespace MathlibExtTest.RingTheory.KrullDimensionSupremumOfHeights

open MetaMathlibExt

example (K : Type*) [Field K] :
    ⨆ p : PrimeSpectrum K, (p.asIdeal.height : WithBot ℕ∞) = 0 := by
  rw [← (ringKrullDim_eq_iSup_height K).1, ringKrullDim_eq_zero_of_field K]

example : ⨆ m : MaximalSpectrum PUnit, (m.asIdeal.height : WithBot ℕ∞) = ⊥ := by
  rw [← (ringKrullDim_eq_iSup_height PUnit).2, ringKrullDim_eq_bot_of_subsingleton]

end MathlibExtTest.RingTheory.KrullDimensionSupremumOfHeights
