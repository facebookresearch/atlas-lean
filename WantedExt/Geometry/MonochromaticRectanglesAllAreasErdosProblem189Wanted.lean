/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Monochromatic rectangles of every area (Erdős Problem 189)

Erdős Problem 189: if `ℝ²` is finitely coloured, must some colour class contain the vertices of a
rectangle of every area?
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import MathlibExt.Geometry.MonochromaticRectanglesAllAreas

@[expose] public section

namespace MathlibExt.Geometry.MonochromaticRectanglesAllAreasErdosProblem189Wanted

/-!
Source: T. F. Bloom, Erdős Problems, Problem #189, https://www.erdosproblems.com/189 (status
DISPROVED (LEAN)). UnsolvedMath record UM-30006756 (`EP-189`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.

A rectangle with vertices `a, b, c, d` (in order) is given by `b - a ⊥ c - b` and `d = a + (c - b)`,
with area `|ab| |bc|`; rotated rectangles are included. A colouring with `n` colours is a map to
`Fin n`. Compared with the formal-conjectures statement `ErdosProblems/189.lean` (equivalent, there
via counterclockwise convex quadrilaterals with perpendicular sides; no code imported).
-/


end MathlibExt.Geometry.MonochromaticRectanglesAllAreasErdosProblem189Wanted
