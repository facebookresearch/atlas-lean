/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Dynamics.EllipticBilliardPonceletShared

namespace EllipticBilliardPonceletSharedTest

open MathlibExt.Dynamics.EllipticBilliardPonceletShared

/-- The Euclidean distance from a point to itself is zero. -/
example (p : ℝ × ℝ) : euclidDist p p = 0 := by
  simp [euclidDist]

/-- The point of eccentric anomaly `0` is the vertex `(a, 0)` of the major axis. -/
example (a b : ℝ) : ellipsePoint a b 0 = (a, 0) := by
  simp [ellipsePoint]

/-- The caustic predicate is the equation of the confocal conic. -/
example (a b lam : ℝ) (p : ℝ × ℝ) :
    OnCaustic a b lam p ↔ p.1 ^ 2 / (a ^ 2 - lam) + p.2 ^ 2 / (b ^ 2 - lam) = 1 :=
  Iff.rfl

/-- A side of an orbit splits at its caustic contact point into `l_i` and `r_i`. -/
example {a b lam : ℝ} {N : ℕ} (O : PonceletOrbit a b lam N) (i : ℕ) :
    O.l i = euclidDist (O.contact i) (O.vertex i) ∧
      O.r i = euclidDist (O.vertex (i + 1)) (O.contact i) :=
  ⟨rfl, rfl⟩

end EllipticBilliardPonceletSharedTest
