/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PFrobeniusStarNumbersPSylvesterCountTwoStar

/-!
# Tests for the `2`-Sylvester number of three consecutive star numbers

Concrete instances and a positivity corollary of
`MathlibExt.NumberTheory.PFrobeniusStarNumbersWanted.pSylvesterCount_two_star`.
-/

namespace MathlibExtTest.NumberTheory.PFrobeniusStarNumbersPSylvesterCountTwoStar

open MathlibExt.NumberTheory.PFrobeniusStarNumbersWanted

example : pSylvesterStarCount 2 6 = 8510 := by
  rw [pSylvesterCount_two_star 6 le_rfl]
  decide

example : pSylvesterStarCount 2 7 = 13176 := by
  rw [pSylvesterCount_two_star 7 (by omega)]
  decide

example : pSylvesterStarCount 2 10 = 36702 := by
  rw [pSylvesterCount_two_star 10 (by omega)]
  decide

example (n : ℕ) (hn : 6 ≤ n) : 0 < pSylvesterStarCount 2 n := by
  rw [pSylvesterCount_two_star n hn]
  omega

end MathlibExtTest.NumberTheory.PFrobeniusStarNumbersPSylvesterCountTwoStar
