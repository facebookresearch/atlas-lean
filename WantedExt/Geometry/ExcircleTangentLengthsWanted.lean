/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
import Mathlib.Geometry.Euclidean.Incenter.Basic
import MathlibExt.Geometry.Euclidean.IncircleTangentLengths

/-!
# Tangent lengths of a triangle's excircle

The excircle opposite a vertex touches the opposite side between its endpoints, splitting it
into segments of lengths the semiperimeter minus the adjacent side lengths; the two outer
tangent segments from the opposite vertex both have length the semiperimeter. The statement
uses the existing exspheres and their touchpoints for a triangle in a two-dimensional real
Euclidean affine space, and includes the symmetry with the incircle touchpoint on the same side.

* Kiran S. Kedlaya, *Geometry Unbound*, version of 17 January 2006, Fact 7.2.1, p. 56.
-/

namespace Affine.Triangle

/-- **Tangent lengths of the excircle.** In a nondegenerate triangle `t` in a two-dimensional
real Euclidean affine space, let `A`, `B`, `C` be the vertices `t.points i`, `t.points (i + 1)`,
`t.points (i + 2)` for a vertex index `i`, with side lengths `a = |BC|`, `b = |CA|`, `c = |AB|`
and semiperimeter `s = (a + b + c) / 2`. Let `E` be the touchpoint of the excircle opposite `A`
on the line `BC`, and `X`, `Y` its touchpoints on the lines `AB`, `AC`. Then `E` lies strictly
between `B` and `C`, with `|BE| = s - c` and `|CE| = s - b`; `X` lies beyond `B` on the ray from
`A` through `B` and `Y` beyond `C` on the ray from `A` through `C`, with `|AX| = |AY| = s`.
Moreover `|BE| = |CT|`, where `T` is the incircle touchpoint on `BC`: the two touchpoints are
symmetric about the midpoint of `BC`. For `i = 0` this is the excircle opposite `A`; other `i`
give the excircles opposite `B` and `C` with the letters permuted.

The singleton sign set `{i}` selects the exsphere opposite vertex `i`; the index of a
touchpoint names its opposite vertex.

Sources: Kiran S. Kedlaya, *Geometry Unbound*, version of 17 January 2006, Fact 7.2.1, p. 56,
https://kskedlaya.org/geometryunbound/gu-060118.pdf; Roger A. Johnson, *Modern Geometry*,
§290, p. 184; Paul Yiu, *Introduction to the Geometry of the Triangle*, version 13.0411,
April 2013, §3.2.2, p. 30. -/
public theorem_wanted excircle_tangent_lengths {V P : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]
    [Fact (Module.finrank ℝ V = 2)] (t : Triangle ℝ P) (i : Fin 3) :
    let A := t.points i
    let B := t.points (i + 1)
    let C := t.points (i + 2)
    let E := t.touchpoint {i} i
    let X := t.touchpoint {i} (i + 2)
    let Y := t.touchpoint {i} (i + 1)
    let T := t.touchpoint ∅ i
    let a := dist B C
    let b := dist C A
    let c := dist A B
    let s := (a + b + c) / 2
    Sbtw ℝ B E C ∧
    dist B E = s - c ∧
    dist C E = s - b ∧
    Sbtw ℝ X B A ∧
    Sbtw ℝ Y C A ∧
    dist A X = s ∧
    dist A Y = s ∧
    dist B E = dist C T

end Affine.Triangle
