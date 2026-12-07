/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import MathlibExt.MeasureTheory.Measure.CoordinateCrossPolytope

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace WantedExt.Geometry.SimplexVolumeDeterminantWanted

/-- **Volume of a simplex as a determinant.** For `n ≥ 1` and arbitrary vertices
`p₀, …, pₙ` in Euclidean `ℝⁿ`, the volume of their convex hull is the absolute
determinant of the matrix with columns `pⱼ₊₁ - p₀`, divided by `n! `. Both sides
vanish exactly when the vertex family is affinely dependent.

For `n = 2`, this is the triangle area formula.

Sources: Wikipedia, *Simplex*, revision 1386848390 (21 November 2026), section
"Volume"; I. Pak, *Lectures on Discrete and Polyhedral Geometry*, §41.6, proof of
Theorem 34.5, https://www.math.ucla.edu/~pak/geompol8.pdf. -/
theorem_wanted volume_convexHull_eq_abs_det (n : ℕ) (hn : 0 < n)
    (p : Fin (n + 1) → EuclideanSpace ℝ (Fin n)) :
    let A : Matrix (Fin n) (Fin n) ℝ := fun i j => (p j.succ - p 0) i
    let V := volume (convexHull ℝ (Set.range p))
    let D := ENNReal.ofReal |A.det| / (n.factorial : ℝ≥0∞)
    V = D ∧ (V = 0 ↔ ¬ AffineIndependent ℝ p) ∧
      (D = 0 ↔ ¬ AffineIndependent ℝ p)

end WantedExt.Geometry.SimplexVolumeDeterminantWanted
