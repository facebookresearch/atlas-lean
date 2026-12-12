/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.LinearAlgebra.CrossProduct

/-! # Local survey observations in an east–north–up frame -/

namespace WantedExt.EarthScience

/-- For real inputs $s,z,\alpha$, the east–north–up offset is
$(s\sin z\sin\alpha,\ s\sin z\cos\alpha,\ s\cos z)$. For a survey observation, $s$ is slope
distance, $z$ is measured from up and $\alpha$ clockwise from north, both in radians.

Source: OpenStax, *Calculus Volume 3*, §2.7, Theorem 2.16,
https://openstax.org/books/calculus-volume-3/pages/2-7-cylindrical-and-spherical-coordinates, with
east as x, north as y, and θ = π/2 − α. -/
public noncomputable def surveyObservationOffset (s z α : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  -- `!₂[...]` would elaborate the exponent `2 : ℝ≥0∞` here, through `instOfNatAtLeastTwo`, whose
  -- proof argument Lean abstracts into a private auxiliary lemma of this definition; the exponent
  -- is taken from the type `EuclideanSpace ℝ (Fin 3)` instead.
  WithLp.toLp _ ![s * Real.sin z * Real.sin α, s * Real.sin z * Real.cos α, s * Real.cos z]

/-- In a fixed right-handed orthonormal east–north–up frame, an idealized observation with
slope distance `s > 0`, zenith `0 < z < π` from up, and azimuth `0 ≤ α < 2π` clockwise
from north determines the offset `F = (s sin z sin α, s sin z cos α, s cos z)` and target
`P = O + b.repr.symm F`. Its slope norm is `s`, its angle from up is `z`, and its horizontal
part has positive length `s sin z` and direction `A α = cos α • north + sin α • east`.
The azimuth is the unique representative in `[0, 2π)` of this horizontal direction.

The spherical-coordinate equalities substitute `ρ = s`, `φ = z`, `θ = π / 2 - α` into
OpenStax's formulas, with east as `x` and north as `y`. Right-handedness is the positive
column determinant relative to the ambient standard basis. The cross product of north
with east is negative up. `A 0 = north`. For every real `t`, the derivative of `A` at `t` is
`T(t) = cos t • east − sin t • north`, and `A(t) × T(t) = −up`. In particular, `T(0) = east`:
increasing azimuth turns clockwise when viewed from positive up towards the origin.

Up is the chosen local vertical and north the declared horizontal reference. All lengths
use one common unit. Trigonometric arguments are radians; multiply degree readings by `π / 180`.
The horizontal distance here is local Euclidean distance and is not automatically a map-grid
or ellipsoidal distance; field interpretation also requires reference-surface and datum context.

Sources: Penn State GEOG 160, §5.5, §§5.5.1–5.5.3,
https://courses.ems.psu.edu/geog160/node/1926;
University of Texas at Tyler, CENG 2336 Geomatics, Fall 2026 syllabus, outcomes 2–3 and the
distance/angle lecture topics;
OpenStax, *Calculus Volume 3*, §2.7, Theorem 2.16, "Converting among Spherical, Cylindrical,
and Rectangular Coordinates",
https://openstax.org/books/calculus-volume-3/pages/2-7-cylindrical-and-spherical-coordinates.
OpenStax gives the spherical-to-rectangular formulas. Clockwise from the declared north is the
azimuth convention used here. Penn State supplies surveying context; the UT Tyler syllabus is cited
for the course outcomes only. The moving-frame identities are not attributed to these sources. -/
public theorem_wanted surveyObservation_enu
    (b : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)))
    (h_rightHanded : 0 < Matrix.det (fun i j : Fin 3 => b j i))
    (O : EuclideanSpace ℝ (Fin 3)) (s z α : ℝ)
    (hs : 0 < s) (hz : 0 < z ∧ z < Real.pi) (hα : 0 ≤ α ∧ α < 2 * Real.pi) :
    let F := surveyObservationOffset s z α
    let P := O + b.repr.symm F
    let H := P - O - (inner ℝ (P - O) (b 2)) • b 2
    let A : ℝ → EuclideanSpace ℝ (Fin 3) :=
      fun t => Real.cos t • b 1 + Real.sin t • b 0
    let T : ℝ → EuclideanSpace ℝ (Fin 3) :=
      fun t => Real.cos t • b 0 - Real.sin t • b 1
    F 0 = s * Real.sin z * Real.cos (Real.pi / 2 - α) ∧
    F 1 = s * Real.sin z * Real.sin (Real.pi / 2 - α) ∧
    P - O = (F 0) • b 0 + (F 1) • b 1 + (F 2) • b 2 ∧
    ‖P - O‖ = s ∧
    InnerProductGeometry.angle (P - O) (b 2) = z ∧
    H = (s * Real.sin z) • A α ∧
    ‖H‖ = s * Real.sin z ∧
    0 < ‖H‖ ∧
    (∀ β : ℝ, 0 ≤ β ∧ β < 2 * Real.pi →
      (H = (s * Real.sin z) • A β ↔ β = α)) ∧
    crossProduct (fun i => b 1 i) (fun i => b 0 i) = (fun i => -(b 2 i)) ∧
    A 0 = b 1 ∧ T 0 = b 0 ∧
    (∀ t : ℝ, HasDerivAt A (T t) t ∧
      crossProduct (fun i => A t i) (fun i => T t i) = (fun i => -(b 2 i)))

end WantedExt.EarthScience
