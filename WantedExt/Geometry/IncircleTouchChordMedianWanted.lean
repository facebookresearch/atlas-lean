/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Geometry.Euclidean.Incenter.Basic
public import Mathlib.LinearAlgebra.AffineSpace.Midpoint
public import MathlibExt.Geometry.Euclidean.SimsonWallace

/-!
# The touch chord, the median and the inradius to a side concur
-/

open scoped Affine

namespace Affine.Triangle

/-- **The touch chord, the median and the inradius to a side concur.**
Let `ABC` be a nondegenerate triangle in a two-dimensional real Euclidean affine space.
Let its incircle have center `I` and touch `BC`, `CA`, `AB` at `D`, `E`, `F`, respectively,
and let `M` be the midpoint of `BC`. There exists a point on all three whole lines
`EF`, `DI`, and `AM`, including when `AB` and `AC` have equal lengths.

Source: Yufei Zhao, *Lemmas in Euclidean Geometry*, IMO training notes (2007), Lemma 7,
https://yufeizhao.com/olympiad/geolemmas.pdf. -/
public theorem_wanted touchChord_inradius_median_concur
    {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] [Fact (Module.finrank ℝ V = 2)]
    (t : Triangle ℝ P) :
    ∃ N : P,
      N ∈ line[ℝ, t.touchpoint ∅ 1, t.touchpoint ∅ 2] ∧
      N ∈ line[ℝ, t.touchpoint ∅ 0, t.incenter] ∧
      N ∈ line[ℝ, t.points 0, midpoint ℝ (t.points 1) (t.points 2)]

end Affine.Triangle
