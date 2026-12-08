/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Geometry.Euclidean.Incenter.Basic
public import Mathlib.Geometry.Euclidean.MongePoint
public import Mathlib.Geometry.Euclidean.Simplex

@[expose] public section

open EuclideanGeometry

namespace WantedExt.Geometry.OrthicTriangleWanted

/-- The altitude feet of an acute triangle in a two-dimensional real Euclidean affine space
are affinely independent, and its orthocenter is the incenter of their triangle: it lies in
that triangle's interior and bisects each of its three unoriented vertex angles internally.
The vertices and their corresponding altitude feet are indexed by `0`, `1`, and `2`.

Sources: Roger A. Johnson, *Modern Geometry* (1929), §253 d, p. 163,
https://archive.org/details/bwb_P9-AFM-481; Kiran S. Kedlaya, *Geometry Unbound*
(version of 17 January 2006), Fact 7.3.2, p. 59 (with acuteness implicit),
https://kskedlaya.org/geometryunbound/gu-060118.pdf; Wikipedia, *Orthocenter*,
revision 1368357951, section on the orthic triangle,
https://en.wikipedia.org/w/index.php?title=Orthocenter&oldid=1368357951. -/
theorem_wanted orthocenter_eq_orthicTriangle_incenter_wanted
    {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] (hdim : Module.finrank ℝ V = 2)
    (t : Affine.Triangle ℝ P) (hacute : t.AcuteAngled) :
    ∃ hfeet : AffineIndependent ℝ t.altitudeFoot,
      let orthic : Affine.Triangle ℝ P := ⟨t.altitudeFoot, hfeet⟩
      t.orthocenter = orthic.incenter ∧
      t.orthocenter ∈ orthic.interior ∧
      ∠ (orthic.points 1) (orthic.points 0) t.orthocenter =
        ∠ t.orthocenter (orthic.points 0) (orthic.points 2) ∧
      ∠ (orthic.points 2) (orthic.points 1) t.orthocenter =
        ∠ t.orthocenter (orthic.points 1) (orthic.points 0) ∧
      ∠ (orthic.points 0) (orthic.points 2) t.orthocenter =
        ∠ t.orthocenter (orthic.points 2) (orthic.points 1)

end WantedExt.Geometry.OrthicTriangleWanted
