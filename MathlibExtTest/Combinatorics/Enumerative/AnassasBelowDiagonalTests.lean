/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.AnassasBelowDiagonal

open Finset MetaMathlibExt

-- Keep the formula and its integer-valued factors available to downstream users.
example (m k p : ℕ) (hp : p ≤ k) :
    (anassasBelow m k p : ℤ) =
      ∑ j ∈ range (p + 1),
        (∏ t ∈ range j, ((m : ℤ) - k + j - t)) * Ring.choose ((k : ℤ) - p - 1) j *
          ((k - j).choose (k - p) : ℤ) * extStirlingSecond (m + 1 : ℕ) ((m : ℤ) - k + j + 1) :=
  anassasBelow_eq_sum m k p hp

-- The empty board admits the empty placement but no nonempty placement.
example : (anassasBelow 0 0 0 : ℤ) = 1 := (anassasBelow_eq_sum 0 0 0 (by decide)).trans (by decide)
example : (anassasBelow 0 2 2 : ℤ) = 0 := (anassasBelow_eq_sum 0 2 2 (by decide)).trans (by decide)

-- No marked pieces, one marked piece, and the all-marked alternating boundary.
example : (anassasBelow 3 2 0 : ℤ) = 7 := (anassasBelow_eq_sum 3 2 0 (by decide)).trans (by decide)
example : (anassasBelow 3 1 1 : ℤ) = 3 := (anassasBelow_eq_sum 3 1 1 (by decide)).trans (by decide)
example : (anassasBelow 3 2 1 : ℤ) = 14 := (anassasBelow_eq_sum 3 2 1 (by decide)).trans (by decide)
example : (anassasBelow 3 2 2 : ℤ) = 1 := (anassasBelow_eq_sum 3 2 2 (by decide)).trans (by decide)

-- Impossible placements with, respectively, a negative Stirling column and cancellation.
example : (anassasBelow 2 4 1 : ℤ) = 0 := (anassasBelow_eq_sum 2 4 1 (by decide)).trans (by decide)
example : (anassasBelow 3 3 3 : ℤ) = 0 := (anassasBelow_eq_sum 3 3 3 (by decide)).trans (by decide)
