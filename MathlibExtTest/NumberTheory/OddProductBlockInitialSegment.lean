/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.OddProductBlockInitialSegment

/-! # Boundary cases for dyadic odd-product blocks -/

namespace MathlibExtTest.NumberTheory.OddProductBlockInitialSegment

open MetaMathlibExt

-- At the lower endpoint the initial segment has just one factor, 9.
example : oddProductBlock 4 = 19305 ∧ oddRangeProduct 9 9 = 9 := by decide
example : (2 : ℤ) ^ 3 ∣ 19305 - 9 ^ 4 := by decide

-- At the upper endpoint for m = 5 the first four odd factors must be squared.
example : oddRangeProduct 17 23 = 156009 ∧ oddProductBlock 5 % 256 = 17 := by decide
example : (2 : ℤ) ^ 8 ∣ (oddProductBlock 5 : ℤ) - (oddRangeProduct 17 23 : ℤ) ^ 2 :=
  oddProductBlock_congr_initial_segment 5 8 (by decide) (by decide) (by decide)

-- The omitted m = 3, B = 2 case really fails with the original endpoints.
example : ¬ (2 : ℤ) ^ 2 ∣ (oddProductBlock 3 : ℤ) - (oddRangeProduct 5 5 : ℤ) ^ 2 := by decide

end MathlibExtTest.NumberTheory.OddProductBlockInitialSegment
