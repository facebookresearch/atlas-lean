/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.Knot.HeegaardCoordinates
import Mathlib.Tactic

open TorusKnot Set
open scoped unitInterval OnePoint
namespace HeegaardCoordinatesTest

-- On the outer equator of the Euclidean torus the radius is three, not one or two.
example : revolution (0, 0) = WithLp.toLp 2 ![(3:ℝ), 0, 0] := by
  have h := revolution_coordinates 0 0; norm_num at h; exact h

-- Only the unused end angle disappears; the intermediate torus has no identifications.
example (x y u v : UnitAddCircle) (t : I) (h : 0 < t ∧ t < 1) :
    heegaard (t, x, y) = heegaard (t, u, v) ↔ x = u ∧ y = v := by
  rw [heegaard_eq]; simp [h.1.ne', h.2.ne]

example (x y : UnitAddCircle) : heegaard (⟨1/2, by norm_num⟩, x, y) ≠ compactify ∞ := by
  rw [← seam_coordinates]; exact fun e ↦ OnePoint.coe_ne_infty _ (compactify.injective e)

end HeegaardCoordinatesTest
