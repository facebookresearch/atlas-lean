/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.Geometry.CrossingTrapezoidalMap

namespace Cslib.Algorithms.Lean.Geometry.CrossingTrapezoidalMap

/-- **Shape of a face in the crossing-segment trapezoidal map.** Let `S` be a finite set of
segments in general position (`InGeneralPosition S`) and `F` a face of `trapezoidalMap S`.
Then `HasTrapezoidalBounds S F`: for some $l<r$, the face consists of the points $(x,y)$
with $l<x<r$ and $a(x)<y<b(x)$. On $[l,r]$ the lower and upper graphs lie on two respective
supports (input segments or horizontal sides of the unit square), with $a(x)\le b(x)$.
At least one endpoint gap is positive; the other may vanish, allowing a triangle.

Source: ETH Zürich, *Computational Geometry* (autumn 2013), Chapter 10, Definition 10.1
and the following paragraph, p. 100. The unit square and the support-function formulation
are the conventions of this statement. -/
public theorem_wanted face_hasTrapezoidalBounds {S : Finset ((ℝ × ℝ) × (ℝ × ℝ))}
    (hS : InGeneralPosition S) {F : Set (ℝ × ℝ)} (hF : F ∈ (trapezoidalMap S).faces) :
    HasTrapezoidalBounds S F

end Cslib.Algorithms.Lean.Geometry.CrossingTrapezoidalMap
