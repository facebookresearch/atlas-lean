/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Geometry.PlanarConvexHullShared

open Cslib.Algorithms.Lean.Geometry

-- The unit right triangle, traversed counterclockwise, has twice-signed-area `1`.
example : planarTurn (0, 0) (1, 0) (0, 1) = 1 := by
  simp [planarTurn, Matrix.det_fin_two]

-- Swapping the last two points reverses the turn.
example : planarTurn (0, 0) (0, 1) (1, 0) = -1 := by
  simp [planarTurn, Matrix.det_fin_two]

-- The empty point set has no hull vertices.
example : planarHullVertices ∅ = ∅ := by
  simp [planarHullVertices]
