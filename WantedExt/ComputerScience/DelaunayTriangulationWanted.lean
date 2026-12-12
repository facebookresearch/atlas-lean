/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.Geometry.DelaunayTriangulationPredicates
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

@[expose] public section

namespace Cslib.Algorithms.Lean.Geometry

open Classical in
/-- **A finite planar point set in general position has a Delaunay triangulation.**
Let `P` be a set of `n ≥ 3` points in the plane, not all on one line. Suppose that no
three distinct points of `P` are collinear and no four distinct points of `P` are
cocircular. Then `P` has a triangulation in which the open circumdisk of every triangle
contains no point of `P`.

Source: D. M. Mount, CMSC 754: Computational Geometry, Spring 2020,
https://www.cs.umd.edu/class/spring2020/cmsc754/Lects/cmsc754-spring2020-lects.pdf,
Lecture 12, p. 75 (Voronoi dual and circumcircle property); Lecture 13, p. 80
(no four sites cocircular). The statement also assumes no three collinear sites.

Source: Geometric Algorithms, Utrecht University, 2023, “Delaunay triangulations”,
https://ics-websites.science.uu.nl/docs/vakken/ga/2023/slides/slides9.pdf, slide 22
(further reading). -/
theorem_wanted exists_delaunayTriangulation (pts : List (ℝ × ℝ)) (n : ℕ)
    (hcard : pts.toFinset.card = n) (hn : 3 ≤ n)
    (hncol : ¬ Collinear ℝ (↑pts.toFinset : Set (ℝ × ℝ)))
    (hgen3 : ∀ a ∈ pts.toFinset, ∀ b ∈ pts.toFinset, ∀ c ∈ pts.toFinset,
      a ≠ b → a ≠ c → b ≠ c → ¬ Collinear ℝ ({a, b, c} : Set (ℝ × ℝ)))
    (hgen4 : ∀ a ∈ pts.toFinset, ∀ b ∈ pts.toFinset, ∀ c ∈ pts.toFinset,
      ∀ d ∈ pts.toFinset, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      ¬ cocircular a b c d) :
    let P := pts.toFinset
    ∃ tris : Finset ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      isTriangulation P tris ∧ isDelaunay P tris

end Cslib.Algorithms.Lean.Geometry
