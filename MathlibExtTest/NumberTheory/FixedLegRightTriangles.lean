/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.NumberTheory.FixedLegRightTriangles

open MetaMathlibExt

example : ¬ ((21:ℤ)^2 + 21^2 = 30^2) := by
  rw [leg_twenty_one_right_triangles (by decide) (by decide)]; decide

-- The forward map of the equivalence sends the triangle (20, 29) to the factor pair (9, 49).
example : (fixedLegTriangleEquiv 21 (by decide)
    ⟨(20, 29), by decide, by decide, by decide⟩).1 = (9, 49) := rfl

-- The inverse map sends the factor pair (9, 49) back to the triangle (20, 29).
example : ((fixedLegTriangleEquiv 21 (by decide)).symm
    ⟨(9, 49), by decide, by decide, by decide, by decide⟩).1 = (20, 29) := rfl

-- The forward direction of the leg-21 classification on an arbitrary solution.
example (x z : ℤ) (hx : 0 < x) (hz : 0 < z) (h : 21 ^ 2 + x ^ 2 = z ^ 2) :
    (x, z) = (20, 29) ∨ (x, z) = (28, 35) ∨ (x, z) = (72, 75) ∨ (x, z) = (220, 221) := by
  simpa using (leg_twenty_one_right_triangles hx hz).1 h
