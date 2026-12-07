/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import MathlibExt.Geometry.Euclidean.RadicalAxis

@[expose] public section

namespace MathlibExt.Geometry.RadicalAxisWanted

open EuclideanGeometry EuclideanGeometry.Sphere
open scoped Affine InnerProductSpace Pointwise

/-- **Radical axis theorem.** For two circles in the Euclidean plane with distinct centers
and positive radii, the equal-power locus is the line perpendicular to the line of centers
through `O₁ + ((d² + r₁² - r₂²) / (2 * d²)) • (O₂ - O₁)`, where `d = dist O₁ O₂`.
Every common point lies on this line; two distinct common points determine it.

Sources: R. A. Johnson, *Modern Geometry*, Houghton Mifflin, 1929, §45, pp. 31–32;
K. S. Kedlaya, *Geometry Unbound*, version of 17 January 2006, §6.2,
https://kskedlaya.org/geometryunbound/gu-060118.pdf. -/
theorem_wanted radical_axis (s t : Sphere (EuclideanSpace ℝ (Fin 2)))
    (hc : s.center ≠ t.center) (hs : 0 < s.radius) (ht : 0 < t.radius) :
    let d := dist s.center t.center
    let p := s.center +
      ((d ^ 2 + s.radius ^ 2 - t.radius ^ 2) / (2 * d ^ 2)) • (t.center - s.center)
    let L := radicalAxis s t
    (L : Set (EuclideanSpace ℝ (Fin 2))) = {x | s.power x = t.power x} ∧
      L = AffineSubspace.mk' p (ℝ ∙ (t.center - s.center))ᗮ ∧
      Module.finrank ℝ L.direction = 1 ∧
      (∀ x : EuclideanSpace ℝ (Fin 2), x ∈ s → x ∈ t → x ∈ L) ∧
      (∀ x y : EuclideanSpace ℝ (Fin 2), x ≠ y →
        x ∈ s → x ∈ t → y ∈ s → y ∈ t → L = line[ℝ, x, y])

end MathlibExt.Geometry.RadicalAxisWanted
