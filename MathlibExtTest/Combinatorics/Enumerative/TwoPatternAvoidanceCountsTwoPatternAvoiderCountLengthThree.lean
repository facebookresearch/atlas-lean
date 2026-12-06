/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.TwoPatternAvoidanceCountsTwoPatternAvoiderCountLengthThree

/-!
# Tests for length-three two-pattern avoidance counts

All fifteen pairs are checked at length five, and the conditional count is checked
at lengths two, three, and four.
-/

namespace MathlibExtTest.Combinatorics.Enumerative

namespace TwoPatternAvoidanceCountsTwoPatternAvoiderCountLengthThree

open MetaMathlibExt

example : twoPatternAvoiderCount 5 (pattern3 ![0, 1, 2]) (pattern3 ![0, 2, 1]) = 16 := by
  simpa using (twoPatternAvoiderCount_length_three (n := 5) (by decide)).1.1

example : twoPatternAvoiderCount 5 (pattern3 ![0, 1, 2]) (pattern3 ![1, 0, 2]) = 16 := by
  simpa using (twoPatternAvoiderCount_length_three (n := 5) (by decide)).1.2.1

example : twoPatternAvoiderCount 5 (pattern3 ![2, 1, 0]) (pattern3 ![1, 2, 0]) = 16 := by
  simpa using (twoPatternAvoiderCount_length_three (n := 5) (by decide)).1.2.2.1

example : twoPatternAvoiderCount 5 (pattern3 ![2, 1, 0]) (pattern3 ![2, 0, 1]) = 16 := by
  simpa using (twoPatternAvoiderCount_length_three (n := 5) (by decide)).1.2.2.2

example : twoPatternAvoiderCount 5 (pattern3 ![1, 2, 0]) (pattern3 ![2, 0, 1]) = 16 := by
  simpa using (twoPatternAvoiderCount_length_three (n := 5) (by decide)).2.1.1

example : twoPatternAvoiderCount 5 (pattern3 ![0, 2, 1]) (pattern3 ![1, 0, 2]) = 16 := by
  simpa using (twoPatternAvoiderCount_length_three (n := 5) (by decide)).2.1.2

example : twoPatternAvoiderCount 5 (pattern3 ![1, 0, 2]) (pattern3 ![2, 0, 1]) = 16 := by
  simpa using (twoPatternAvoiderCount_length_three (n := 5) (by decide)).2.2.1.1

example : twoPatternAvoiderCount 5 (pattern3 ![0, 2, 1]) (pattern3 ![1, 2, 0]) = 16 := by
  simpa using (twoPatternAvoiderCount_length_three (n := 5) (by decide)).2.2.1.2

example : twoPatternAvoiderCount 5 (pattern3 ![1, 0, 2]) (pattern3 ![1, 2, 0]) = 16 := by
  simpa using (twoPatternAvoiderCount_length_three (n := 5) (by decide)).2.2.2.1.1

example : twoPatternAvoiderCount 5 (pattern3 ![0, 2, 1]) (pattern3 ![2, 0, 1]) = 16 := by
  simpa using (twoPatternAvoiderCount_length_three (n := 5) (by decide)).2.2.2.1.2

example : twoPatternAvoiderCount 5 (pattern3 ![0, 2, 1]) (pattern3 ![2, 1, 0]) = 11 := by
  simpa only [show 1 + Nat.choose 5 2 = 11 by decide] using
    (twoPatternAvoiderCount_length_three (n := 5) (by decide)).2.2.2.2.1.1

example : twoPatternAvoiderCount 5 (pattern3 ![0, 1, 2]) (pattern3 ![1, 2, 0]) = 11 := by
  simpa only [show 1 + Nat.choose 5 2 = 11 by decide] using
    (twoPatternAvoiderCount_length_three (n := 5) (by decide)).2.2.2.2.1.2.1

example : twoPatternAvoiderCount 5 (pattern3 ![0, 1, 2]) (pattern3 ![2, 0, 1]) = 11 := by
  simpa only [show 1 + Nat.choose 5 2 = 11 by decide] using
    (twoPatternAvoiderCount_length_three (n := 5) (by decide)).2.2.2.2.1.2.2.1

example : twoPatternAvoiderCount 5 (pattern3 ![1, 0, 2]) (pattern3 ![2, 1, 0]) = 11 := by
  simpa only [show 1 + Nat.choose 5 2 = 11 by decide] using
    (twoPatternAvoiderCount_length_three (n := 5) (by decide)).2.2.2.2.1.2.2.2

example : twoPatternAvoiderCount 5 (pattern3 ![0, 1, 2]) (pattern3 ![2, 1, 0]) = 0 := by
  simpa using (twoPatternAvoiderCount_length_three (n := 5) (by decide)).2.2.2.2.2

example : twoPatternAvoiderCount 2 (pattern3 ![0, 1, 2]) (pattern3 ![2, 1, 0]) = 2 := by
  simpa using (twoPatternAvoiderCount_length_three (n := 2) (by decide)).2.2.2.2.2

example : twoPatternAvoiderCount 3 (pattern3 ![0, 1, 2]) (pattern3 ![2, 1, 0]) = 4 := by
  simpa using (twoPatternAvoiderCount_length_three (n := 3) (by decide)).2.2.2.2.2

example : twoPatternAvoiderCount 4 (pattern3 ![0, 1, 2]) (pattern3 ![2, 1, 0]) = 4 := by
  simpa using (twoPatternAvoiderCount_length_three (n := 4) (by decide)).2.2.2.2.2

end TwoPatternAvoidanceCountsTwoPatternAvoiderCountLengthThree

end MathlibExtTest.Combinatorics.Enumerative
