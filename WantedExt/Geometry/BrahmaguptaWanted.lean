/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Geometry.Euclidean.Sphere.Power
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

open EuclideanGeometry
open scoped RealInnerProductSpace

namespace MathlibExt.Geometry.BrahmaguptaWanted

/-- **Brahmagupta's theorem.** Let `A`, `B`, `C`, `D` be pairwise distinct concyclic points
in the Euclidean plane whose diagonals intersect at `M` strictly inside both. If the diagonals
are perpendicular, the line through `M` perpendicular to `BC` contains the midpoint of `AD`.
The conclusion uses an inner product, including when the midpoint equals `M`.

Source: M. N. Murthy, *Brahmagupta's theorem*, At Right Angles, November 2019, pp. 27–28,
https://publications.azimpremjiuniversity.edu.in/2129/. See also K. S. Kedlaya,
*Geometry Unbound*, version of 17 January 2006, §8.2, Problem 2,
https://kskedlaya.org/geometryunbound/gu-060118.pdf. -/
theorem_wanted inner_midpoint_vsub_side_eq_zero_of_orthodiagonal
    (A B C D M : EuclideanSpace ℝ (Fin 2))
    (hAB : A ≠ B) (hAC_ne : A ≠ C) (hAD : A ≠ D)
    (hBC : B ≠ C) (hBD_ne : B ≠ D) (hCD : C ≠ D)
    (hcyc : Cospherical ({A, B, C, D} : Set (EuclideanSpace ℝ (Fin 2))))
    (hAC : Sbtw ℝ A M C) (hBD : Sbtw ℝ B M D)
    (horth : ⟪C -ᵥ A, D -ᵥ B⟫ = 0) :
    ⟪midpoint ℝ A D -ᵥ M, C -ᵥ B⟫ = 0

end MathlibExt.Geometry.BrahmaguptaWanted
