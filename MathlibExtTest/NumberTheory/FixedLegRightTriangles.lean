/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.FixedLegRightTriangles

open MetaMathlibExt

example : ¬ ((21:ℤ)^2 + 21^2 = 30^2) := by
  rw [leg_twenty_one_right_triangles (by decide) (by decide)]; decide
