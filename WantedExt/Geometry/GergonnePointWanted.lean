/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Geometry.Affine.CevaConverse
public import MathlibExt.Geometry.CevaConverse
public import MathlibExt.Geometry.Euclidean.IncircleTangentLengths

@[expose] public section

set_option autoImplicit false

open scoped Affine

namespace Affine.Triangle

/-- **The Gergonne point.** For a nondegenerate triangle in a two-dimensional real Euclidean
affine space, the three lines joining each vertex to the opposite incircle touchpoint have a
common point in the strict interior of the triangle. The vertices are `t.points i`, and the
empty sign set in `t.touchpoint ∅ i` selects the incircle touchpoint on the side opposite
vertex `i`. The interior is the simplex interior `t.interior`.

Sources: Kiran S. Kedlaya, *Geometry Unbound*, version of 17 January 2006, Fact 7.4.1, p. 60,
<https://kskedlaya.org/geometryunbound/gu-060118.pdf>;
Roger A. Johnson, *Modern Geometry* (1929), §291 a, p. 184,
<https://archive.org/details/bwb_P9-AFM-481>;
Paul Yiu, *Introduction to the Geometry of the Triangle*, version 13.0411, April 2013,
§3.2.2, pp. 29–30,
<https://web.archive.org/web/20230418101349/http://math.fau.edu/Yiu/YIUIntroductionToTriangleGeometry130411.pdf>.
-/
public theorem_wanted gergonne_point_exists
    {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
    [NormedAddTorsor V P] [Fact (Module.finrank ℝ V = 2)] (t : Affine.Triangle ℝ P) :
    ∃ G_e : P, (∀ i : Fin 3, G_e ∈ line[ℝ, t.points i, t.touchpoint ∅ i]) ∧
      G_e ∈ t.interior

end Affine.Triangle
