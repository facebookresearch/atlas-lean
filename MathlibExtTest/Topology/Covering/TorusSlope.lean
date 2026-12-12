/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Covering.TorusSlope
import Mathlib.Topology.Covering.FundamentalGroupCircle
import Mathlib.Tactic

noncomputable section

open Set TorusSlope Topology
open scoped unitInterval

private abbrev U := UnitAddCircle

-- The two projections of one positive traversal have winding numbers 2 and 3, in that order.
private def trefoilLoop : Path (0 : U × U) 0 :=
  (AddCircle.zsmulLoop 1 0 2 |>.prod (AddCircle.zsmulLoop 1 0 3)).cast
    (by apply Prod.ext <;> simp) (by apply Prod.ext <;> simp)

example (t : I) : trefoilLoop t = curve 2 3 ((t.val : ℝ) : U) := by
  apply Prod.ext
  · change ((↑((2 : ℤ) • ((t : ℝ) * 1) + 0) : U)) = 2 • ((t : ℝ) : U)
    simp [← AddCircle.coe_nsmul]
  · change ((↑((3 : ℤ) • ((t : ℝ) * 1) + 0) : U)) = 3 • ((t : ℝ) : U)
    simp [← AddCircle.coe_nsmul]

example : AddCircle.windingNumber (FundamentalGroup.fromPath
    (.mk (trefoilLoop.map (f := Prod.fst) continuous_fst))) = 2 ∧
    AddCircle.windingNumber (FundamentalGroup.fromPath
    (.mk (trefoilLoop.map (f := Prod.snd) continuous_snd))) = 3 :=
  ⟨AddCircle.windingNumber_zsmulLoop 0 2, AddCircle.windingNumber_zsmulLoop 0 3⟩

example : IsClosedEmbedding (fun z : Circle ↦ (z ^ 2, z ^ 3)) ∧
    ¬ IsClosedEmbedding (fun z : Circle ↦ (z ^ 4, z ^ 6)) :=
  ⟨(isClosedEmbedding_powerPair_iff (by decide)).mpr (by decide),
    mt (isClosedEmbedding_powerPair_iff (by decide)).mp (by decide)⟩

-- A second traversal does not create a second component: the image is unchanged and the
-- two sheets over a marked point differ by half a turn, including for a nonzero mark.
example : range (curve 4 6) = range (curve 2 3) := range_primitive (by decide)

example : IsCoveringMap (rangeFactorization (curve 4 6)) := covering_range (by decide)

example (x : U) : Nat.card {y : U // curve 4 6 y = curve 4 6 x} = 2 := card_fiber (by decide) x

example (x : U) : (sheetEquiv (m := 4) (n := 6) (by decide) x 1).val =
    x + (((1 / 2 : ℝ)) : U) := by
  rw [sheetEquiv_apply]
  simpa using congrArg (x + ·) (ZMod.toAddCircle_natCast (N := 2) 1)

example (x : U) : (sheetEquiv (m := 4) (n := 6) (by decide) x).symm
    ⟨x, rfl⟩ = 0 := by
  apply (sheetEquiv (m := 4) (n := 6) (by decide) x).injective
  rw [Equiv.apply_symm_apply]
  apply Subtype.ext
  rw [sheetEquiv_apply, map_zero, add_zero]

-- The transverse coordinate is not discarded by the torus homeomorphism.
example (u v : U) :
    let z := (coordinates (m := 2) (n := 3) (by decide)).symm (u, v)
    (2 : ℤ) • z.2 - (3 : ℤ) • z.1 = v :=
  congrArg Prod.snd ((coordinates (m := 2) (n := 3) (by decide)).apply_symm_apply (u, v))

example (v : U) (hv : v ≠ 0) :
    (coordinates (m := 2) (n := 3) (by decide)).symm (0, v) ∉ range (curve 2 3) := by
  rintro ⟨t, ht⟩
  have e := congrArg (coordinates (m := 2) (n := 3) (by decide)) ht
  rw [coordinates_curve, Homeomorph.apply_symm_apply] at e
  exact hv (congrArg Prod.snd e).symm

example : IsClosedEmbedding (curve 0 1) :=
  (TorusSlope.isClosedEmbedding_iff (by decide)).mpr (by decide)

example (x : U) : curve 0 0 x = (0, 0) := by simp [curve]
