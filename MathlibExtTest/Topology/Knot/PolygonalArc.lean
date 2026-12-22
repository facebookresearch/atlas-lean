/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Topology.Knot.PolygonalArc

@[expose] public section

namespace PolygonalArcTest

open MathlibExt.Topology.ConwayKnotShared.KnotTheory
open MathlibExt.Topology.PolygonalArc

private noncomputable def point (x : ℝ) : R3 := BraidClosure.mkR3 x 0 0

private theorem segment_isArc {a b : ℝ} (h : a < b) : IsArc [point a, point b] := by
  apply isArc_of_strictMono (fun p : R3 => p 0) (coord_lineMap 0)
  simpa [point] using h

/-- Two simple segments meeting only at their common endpoint glue to an arc. -/
example : IsArc ([point 0, point 1] ++ [point 1, point 2].tail) := by
  apply (segment_isArc (by norm_num)).append_tail (segment_isArc (by norm_num))
    (by simp) (by simp) (by simp [point])
  intro p hpLeft hpRight
  have hpLe : p 0 ≤ 1 :=
    ge_on_pathSet (fun q : R3 => q 0) (coord_lineMap 0)
      (fun q hq => by simp [point] at hq ⊢; rcases hq with rfl | rfl <;> norm_num) hpLeft
  have hpGe : 1 ≤ p 0 :=
    le_on_pathSet (fun q : R3 => q 0) (coord_lineMap 0)
      (fun q hq => by simp [point] at hq ⊢; rcases hq with rfl | rfl <;> norm_num) hpRight
  have hpCoord : p 0 = 1 := le_antisymm hpLe hpGe
  apply eq_of_strictMono (fun q : R3 => q 0) (coord_lineMap 0)
    (show [point 0, point 1].IsChain (fun q r => q 0 < r 0) by norm_num [point]) hpLeft
    (getLast_mem_pathSet (by simp))
  simpa [point] using hpCoord

end PolygonalArcTest
