/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.TriangularSquareRatios

open MetaMathlibExt

example : ¬ (triangularSquarePairs (-1)).Nonempty := by
  intro h; exact (by decide : ¬(0:ℚ) < -1) ((triangular_over_square_iff _).1.mp h).1
