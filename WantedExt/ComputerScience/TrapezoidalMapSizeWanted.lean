/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.Geometry.TrapezoidalMapSize

namespace Cslib.Algorithms.Lean.Geometry.TrapezoidalMapInput

/-- **Size of a trapezoidal map.** For a finite set of `n` nonvertical segments strictly
inside a nondegenerate rectangle, meeting only at shared endpoints and with distinct
horizontal coordinates for distinct endpoints, the trapezoidal map has at most `6 * n + 4`
distinct vertices and a finite set of at most `3 * n + 1` trapezoids. Vertices are rectangle
corners, distinct input endpoints and vertical first hits. Faces include triangles when
one vertical side collapses; the input may be empty.

Source: David M. Mount, *CMSC 754: Computational Geometry*, University of Maryland,
Spring 2020, Lecture 8, p. 54,
<https://www.cs.umd.edu/class/spring2020/cmsc754/Lects/cmsc754-spring2020-lects.pdf>. -/
public theorem_wanted trapezoidalMap_size_bound (D : TrapezoidalMapInput) :
    D.mapVertices.card ≤ 6 * D.segments.card + 4 ∧
    (trapezoidalMap D).val.Finite ∧
    (trapezoidalMap D).val.ncard ≤ 3 * D.segments.card + 1

end Cslib.Algorithms.Lean.Geometry.TrapezoidalMapInput
