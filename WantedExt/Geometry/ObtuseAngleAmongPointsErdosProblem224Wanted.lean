/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Obtuse angles among `2^d + 1` points (Erdős Problem 224)

Erdős Problem 224: if `A ⊆ ℝ^d` is any set of `2^d + 1` points, then some three points of `A`
determine an obtuse angle.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
public import MathlibExt.Geometry.DanzerGrunbaum

@[expose] public section

namespace MathlibExt.Geometry.ObtuseAngleAmongPointsErdosProblem224Wanted

/-!
Source: T. F. Bloom, Erdős Problems, Problem #224, https://www.erdosproblems.com/224 (status PROVED
(LEAN)). UnsolvedMath record UM-30006776 (`EP-224`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

An obtuse angle is `∠ y x z > π / 2` (`EuclideanGeometry.angle`) at a point `x` of `A` for two other
points `y, z` of `A`; collinear triples give the angle `π`. Compared with the formal-conjectures
statement `ErdosProblems/224.lean` (`⟪y - x, z - x⟫ < 0`, equivalent; no code imported).
-/



end MathlibExt.Geometry.ObtuseAngleAmongPointsErdosProblem224Wanted
