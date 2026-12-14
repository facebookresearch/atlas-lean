/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Bioinformatics.Motifs.AccessibleScoreDefs

/-!
# Tests of the definitions behind the hardness of exact P-values

The two-letter background, the sign-and-magnitude outputs and the rank search.
-/

open WantedExt.Biology.AccessibleScoreWanted

-- The background with `true` probability `a / d` and `false` probability `(d - a) / d`.
example : binaryBackground 1 4 true = 1 / 4 := by simp [binaryBackground]

example : binaryBackground 1 4 false = 3 / 4 := by simp [binaryBackground]

-- A set sign bit denotes negation.
example : signedOutput (true, 3) = -3 := by simp [signedOutput]

example : signedOutput (false, 3) = 3 := by simp [signedOutput]

-- Out of fuel, the search gives up; with an empty range it gives up too.
example : searchRanks (fun k => (10 : ℤ) - k) 7 0 1 4 = false := rfl

example : searchRanks (fun k => (10 : ℤ) - k) 7 3 3 2 = false := by decide

-- A target found at the first middle rank.
example : searchRanks (fun k => (10 : ℤ) - k) 8 1 1 3 = true := by decide
