/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Biophysics.LoopFlippingTemplateGeometry

import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The explicit Figure S24 hook turn

The source and target polylines are related edge-by-edge by the ambient horizontal shear defined in
`LoopFlippingTemplateGeometry`. This file promotes the vertex and edge calculations to an equality
of polygonal images and hence to an unoriented ambient isotopy of simple knots.
-/

@[expose] public section

namespace Domains.Biology.Biophysics.LoopFlippingSymmetries.TemplateGeometry

open AffineMap
open MathlibExt.Topology.ConwayKnotShared.KnotTheory

/-- At every parameter in one period, the Figure S24 shear sends the `RR(+, 0, 0)` polyline to the
`RL(+, 0, -1)` polyline.

Source: derived here. -/
theorem hookTurn_plCurve {t : ℝ}
    (ht : t ∈ Set.Ico (0 : ℝ) (rrVertices.length : ℝ)) :
    hookTurn.H 1 (plCurve rrPosZeroZero.vertices t) =
      plCurve rlPosZeroNegOne.vertices t := by
  obtain ⟨i, u, hu, hit, hrr⟩ := plCurve_eq_lineMap ht
  have hfloor : Int.floor t = (i.val : ℤ) := by
    apply Int.floor_eq_iff.mpr
    constructor
    · rw [hit]
      exact_mod_cast (show (i.val : ℝ) ≤ i.val + u by linarith [hu.1])
    · rw [hit]
      norm_num
      linarith [hu.2]
  have htRL : t ∈ Set.Ico (0 : ℝ) (rlVertices.length : ℝ) := by
    simpa [rrVertices, rlVertices] using ht
  have hn : 0 < (rlVertices.length : ℝ) := htRL.1.trans_lt htRL.2
  have hn' : rlVertices.length ≠ 0 := by exact_mod_cast hn.ne'
  have hquot : Int.floor (t / (rlVertices.length : ℝ)) = 0 :=
    Int.floor_eq_zero_iff.mpr ⟨div_nonneg htRL.1 hn.le, (div_lt_one hn).mpr htRL.2⟩
  have hiRL : i.val < rlVertices.length := by
    simpa [rrVertices, rlVertices] using i.isLt
  have hnextRL : (i.val + 1) % rlVertices.length < rlVertices.length :=
    Nat.mod_lt _ (Nat.pos_of_ne_zero hn')
  have hrl : plCurve rlPosZeroNegOne.vertices t =
      lineMap (toR3 rlVertices[i.val])
        (toR3 (rlVertices.get ⟨(i.val + 1) % rlVertices.length, hnextRL⟩)) u := by
    simp only [rlPosZeroNegOne, plCurve, List.length_map, dite_eq_right hn', hquot,
      Int.cast_zero, mul_zero, sub_zero, hfloor, Int.toNat_natCast, lineMap_apply_module,
      List.getElem_map, Nat.mod_eq_of_lt hiRL]
    rw [show t - (i.val : ℝ) = u by linarith [hit]]
    rw [List.get_eq_getElem]
  calc
    hookTurn.H 1 (plCurve rrPosZeroZero.vertices t) =
        hookTurn.H 1
          (lineMap (toR3 rrVertices[i.val]) (toR3 rrVertices[(finish i).val]) u) :=
      congrArg (hookTurn.H 1) hrr
    _ = lineMap (hookTurn.H 1 (toR3 rrVertices[i.val]))
          (hookTurn.H 1 (toR3 rrVertices[(finish i).val])) u := hookTurn_lineMap i u hu
    _ = lineMap (toR3 rlVertices[i.val])
          (toR3 rlVertices[(finish i).val]) u := by
      congr 2
      · exact hookTurn_vertex i
      · exact hookTurn_vertex (finish i)
    _ = lineMap (toR3 rlVertices[i.val])
          (toR3 (rlVertices.get ⟨(i.val + 1) % rlVertices.length, hnextRL⟩)) u := by
      congr 2
    _ = plCurve rlPosZeroNegOne.vertices t := hrl.symm

/-- The final shear carries the entire `RR(+, 0, 0)` polygonal image onto the
`RL(+, 0, -1)` image.

Source: derived here. -/
theorem hookTurn_image :
    hookTurn.H 1 '' rrPosZeroZero.image = rlPosZeroNegOne.image := by
  ext p
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    have htRR : t ∈ Set.Ico (0 : ℝ) (rrVertices.length : ℝ) := by
      simpa [PLKnot.image, rrPosZeroZero] using ht
    refine ⟨t, ?_, (hookTurn_plCurve htRR).symm⟩
    simpa [rrVertices, rlVertices, rlPosZeroNegOne] using htRR
  · rintro ⟨t, ht, rfl⟩
    have htRR : t ∈ Set.Ico (0 : ℝ) (rrVertices.length : ℝ) := by
      simpa [rrVertices, rlVertices, rlPosZeroNegOne] using ht
    exact ⟨plCurve rrPosZeroZero.vertices t, ⟨t, by
      simpa [rrPosZeroZero] using htRR, rfl⟩, hookTurn_plCurve htRR⟩

/-- Figure S24's special hook turn is a proved unoriented ambient isotopy, not an assumed
configuration relation.

Source: Erica Flapan, Adam He and Helen Wong, “Topological descriptions of protein folding”,
Proc. Natl. Acad. Sci. USA 116 (2019), 9360–9369, DOI: 10.1073/pnas.1808312116, SI Appendix §3,
Proposition 1(2) and Fig. S24, pp. 10–11. The explicit ambient isotopy is derived here. -/
theorem rrPosZeroZero_isotopic_rlPosZeroNegOne :
    rrPosZeroZero.Isotopic rlPosZeroNegOne :=
  ⟨hookTurn, hookTurn_image⟩

/-- The target of the Figure S24 hook turn is also an embedded polygonal knot.

Source: derived here. -/
theorem rlPosZeroNegOne_isSimple : rlPosZeroNegOne.IsSimple := by
  intro s t hs ht heq
  have hsRR : s ∈ Set.Ico (0 : ℝ) (rrVertices.length : ℝ) := by
    simpa [rrVertices, rlVertices, rlPosZeroNegOne] using hs
  have htRR : t ∈ Set.Ico (0 : ℝ) (rrVertices.length : ℝ) := by
    simpa [rrVertices, rlVertices, rlPosZeroNegOne] using ht
  have hinj : Function.Injective (hookTurn.H 1) := by
    intro p q hpq
    have h := congrArg (hookTurn.Hinv 1) hpq
    simpa only [hookTurn.inv_left] using h
  apply rrPosZeroZero_isSimple s t
    (by simpa [rrPosZeroZero] using hsRR) (by simpa [rrPosZeroZero] using htRR)
  apply hinj
  exact (hookTurn_plCurve hsRR).trans (heq.trans (hookTurn_plCurve htRR).symm)

end Domains.Biology.Biophysics.LoopFlippingSymmetries.TemplateGeometry
