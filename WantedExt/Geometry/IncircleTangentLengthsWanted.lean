/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Geometry.Euclidean.Incenter.Basic

namespace Affine.Triangle

/-- In a nondegenerate triangle in a two-dimensional real Euclidean affine space, the two
incircle tangent segments from each vertex have length equal to the semiperimeter minus the
opposite side length. Each touchpoint lies strictly between the vertices of its side, and
all three tangent lengths are positive.

Here `A`, `B`, `C` are the vertices in index order. The empty sign set selects the insphere
(the incircle); `T_A`, `T_B`, `T_C`
are its canonical touchpoints on the lines `BC`, `CA`, `AB`, respectively.

Sources: Paul Yiu, *Introduction to the Geometry of the Triangle*, version 13.0411,
April 2013, §1.2.2, p. 5; Kiran S. Kedlaya, *Geometry Unbound*, version of 17 January 2006,
Fact 7.2.1, p. 56, https://kskedlaya.org/geometryunbound/gu-060118.pdf. -/
public theorem_wanted incircle_tangent_lengths
    {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
    [NormedAddTorsor V P] [Fact (Module.finrank ℝ V = 2)] (t : Affine.Triangle ℝ P) :
    let A := t.points 0
    let B := t.points 1
    let C := t.points 2
    let T_A := t.touchpoint ∅ 0
    let T_B := t.touchpoint ∅ 1
    let T_C := t.touchpoint ∅ 2
    let a := dist B C
    let b := dist C A
    let c := dist A B
    let s := (a + b + c) / 2
    dist A T_B = s - a ∧
    dist A T_C = s - a ∧
    dist B T_C = s - b ∧
    dist B T_A = s - b ∧
    dist C T_A = s - c ∧
    dist C T_B = s - c ∧
    Sbtw ℝ B T_A C ∧
    Sbtw ℝ C T_B A ∧
    Sbtw ℝ A T_C B ∧
    0 < s - a ∧
    0 < s - b ∧
    0 < s - c

end Affine.Triangle
