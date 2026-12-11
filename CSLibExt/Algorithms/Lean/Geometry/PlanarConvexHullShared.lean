/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Orientation and hull vertices of planar point sets

The signed-area orientation test `planarTurn` and the vertex set `planarHullVertices` of a finite
planar point set, shared by the planar convex hull, Jarvis march, Delaunay triangulation and
sorting-reduction statements.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.Geometry

/-- Twice the signed area of the triangle; positive means a counterclockwise turn. -/
def planarTurn (a b c : ℝ × ℝ) : ℝ :=
  Matrix.det !![b.1 - a.1, b.2 - a.2; c.1 - a.1, c.2 - a.2]

/-- The input points that are not convex combinations of the other input points. -/
noncomputable def planarHullVertices (P : Finset (ℝ × ℝ)) : Finset (ℝ × ℝ) := by
  classical
  exact P.filter fun p => p ∉ convexHull ℝ (↑(P.erase p) : Set (ℝ × ℝ))

end Cslib.Algorithms.Lean.Geometry
