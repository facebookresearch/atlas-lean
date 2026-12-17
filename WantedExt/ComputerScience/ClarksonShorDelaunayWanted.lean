/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.Geometry.ClarksonShorDelaunay
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-! # Completeness of the active triangle configurations -/

@[expose] public section

open Finset Cslib.Algorithms.Lean.Geometry

namespace Cslib.Algorithms.Lean.Geometry.ClarksonShor

/-- **Delaunay example of a configuration space.** For a finite set of planar points with
no three collinear and no four cocircular, every sample of at least three points admits a
Delaunay triangulation. Its faces, as unordered vertex sets, are exactly the active triangle
configurations. The forward inclusion is proved separately; existence and completeness of
empty-circle triangles remain to be established here.

Source: ETH Zürich, [*Computational Geometry*, autumn 2013, Chapter 8](https://ti.inf.ethz.ch/ew/courses/CG13/lecture/Chapter%208.pdf),
Lemma 8.1, Definitions 8.2–8.3 and the Delaunay example, pp. 78–80.

The ground-only formulation uses the pinned triangulation and general-position predicates. -/
theorem_wanted triangleConfigurationSpace_active_eq_delaunay_faces (X : Finset (ℝ × ℝ))
    (hgen3 : ∀ a ∈ X, ∀ b ∈ X, ∀ c ∈ X, a ≠ b → a ≠ c → b ≠ c →
      ¬Collinear ℝ ({a, b, c} : Set (ℝ × ℝ)))
    (hgen4 : ∀ a ∈ X, ∀ b ∈ X, ∀ c ∈ X, ∀ d ∈ X,
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d → ¬cocircular a b c d)
    (R : Finset X) (hR : 3 ≤ R.card) :
    let sample := R.image Subtype.val
    let faces (tris : Finset ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))) :=
      tris.image (fun t => ({t.1, t.2.1, t.2.2} : Finset (ℝ × ℝ)))
    (∃ tris, isTriangulation sample tris ∧ isDelaunay sample tris) ∧
      ∀ tris, isTriangulation sample tris → isDelaunay sample tris →
        ((triangleConfigurationSpace X).active R).image (fun A => A.val.image Subtype.val) =
          faces tris

end Cslib.Algorithms.Lean.Geometry.ClarksonShor
