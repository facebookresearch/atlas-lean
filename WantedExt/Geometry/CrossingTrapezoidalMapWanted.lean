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

/-- **Shape of the faces in the trapezoidal map of possibly crossing segments.** Cut the
closed unit square along finitely many nonvertical segments in general position and along the
vertical extensions from their endpoints and proper crossings. Every open face is bounded by
at most two nonvertical supports and at most two vertical sides. A vertical side may collapse,
giving a triangular face. Source: ETH Zürich, *Computational Geometry*, autumn 2013,
Chapter 10, Definition 10.1 and the following paragraph, p. 100. -/
public theorem_wanted face_hasTrapezoidalBounds {S : Finset ((ℝ × ℝ) × (ℝ × ℝ))}
    (hS : InGeneralPosition S) {F : Set (ℝ × ℝ)} (hF : F ∈ (trapezoidalMap S).faces) :
    HasTrapezoidalBounds S F

end Cslib.Algorithms.Lean.Geometry.CrossingTrapezoidalMap
