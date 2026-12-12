/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.ExcircleTangentLengths
import Mathlib.Tactic.NormNum

/-!
# Tests for excircle tangent lengths

These examples apply `Affine.Triangle.excircle_tangent_lengths` to each cyclic vertex index
of a nondegenerate triangle with opposite side lengths `5`, `4`, and `3`. They check the
numerical splitting lengths and both outer tangent lengths, together with strict betweenness
and symmetry with the incircle touchpoint.

* Kiran S. Kedlaya, *Geometry Unbound*, version of 17 January 2006, Fact 7.2.1, p. 56.
-/

namespace MathlibExtTest.Geometry.ExcircleTangentLengths

example {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
    [NormedAddTorsor V P] [Fact (Module.finrank ℝ V = 2)] (t : Affine.Triangle ℝ P)
    (ha : dist (t.points 1) (t.points 2) = 5)
    (hb : dist (t.points 2) (t.points 0) = 4)
    (hc : dist (t.points 0) (t.points 1) = 3) :
    Sbtw ℝ (t.points 1) (t.touchpoint {0} 0) (t.points 2) ∧
    dist (t.points 1) (t.touchpoint {0} 0) = 3 ∧
    dist (t.points 2) (t.touchpoint {0} 0) = 2 ∧
    Sbtw ℝ (t.touchpoint {0} 2) (t.points 1) (t.points 0) ∧
    Sbtw ℝ (t.touchpoint {0} 1) (t.points 2) (t.points 0) ∧
    dist (t.points 0) (t.touchpoint {0} 2) = 6 ∧
    dist (t.points 0) (t.touchpoint {0} 1) = 6 ∧
    dist (t.points 1) (t.touchpoint {0} 0) =
      dist (t.points 2) (t.touchpoint ∅ 0) := by
  have h := t.excircle_tangent_lengths 0
  norm_num [ha, hb, hc] at h
  exact h

example {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
    [NormedAddTorsor V P] [Fact (Module.finrank ℝ V = 2)] (t : Affine.Triangle ℝ P)
    (ha : dist (t.points 1) (t.points 2) = 5)
    (hb : dist (t.points 2) (t.points 0) = 4)
    (hc : dist (t.points 0) (t.points 1) = 3) :
    Sbtw ℝ (t.points 2) (t.touchpoint {1} 1) (t.points 0) ∧
    dist (t.points 2) (t.touchpoint {1} 1) = 1 ∧
    dist (t.points 0) (t.touchpoint {1} 1) = 3 ∧
    Sbtw ℝ (t.touchpoint {1} 0) (t.points 2) (t.points 1) ∧
    Sbtw ℝ (t.touchpoint {1} 2) (t.points 0) (t.points 1) ∧
    dist (t.points 1) (t.touchpoint {1} 0) = 6 ∧
    dist (t.points 1) (t.touchpoint {1} 2) = 6 ∧
    dist (t.points 2) (t.touchpoint {1} 1) =
      dist (t.points 0) (t.touchpoint ∅ 1) := by
  have h := t.excircle_tangent_lengths 1
  norm_num [ha, hb, hc] at h
  exact h

example {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
    [NormedAddTorsor V P] [Fact (Module.finrank ℝ V = 2)] (t : Affine.Triangle ℝ P)
    (ha : dist (t.points 1) (t.points 2) = 5)
    (hb : dist (t.points 2) (t.points 0) = 4)
    (hc : dist (t.points 0) (t.points 1) = 3) :
    Sbtw ℝ (t.points 0) (t.touchpoint {2} 2) (t.points 1) ∧
    dist (t.points 0) (t.touchpoint {2} 2) = 2 ∧
    dist (t.points 1) (t.touchpoint {2} 2) = 1 ∧
    Sbtw ℝ (t.touchpoint {2} 1) (t.points 0) (t.points 2) ∧
    Sbtw ℝ (t.touchpoint {2} 0) (t.points 1) (t.points 2) ∧
    dist (t.points 2) (t.touchpoint {2} 1) = 6 ∧
    dist (t.points 2) (t.touchpoint {2} 0) = 6 ∧
    dist (t.points 0) (t.touchpoint {2} 2) =
      dist (t.points 1) (t.touchpoint ∅ 2) := by
  have h := t.excircle_tangent_lengths 2
  norm_num [ha, hb, hc] at h
  exact h

end MathlibExtTest.Geometry.ExcircleTangentLengths
