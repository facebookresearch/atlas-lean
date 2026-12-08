/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

import MathlibExt.Algebra.Homology.CochainComplex.TensorHom.CoordinateOrthogonality
import MathlibExt.Algebra.Homology.CochainComplex.TensorHom.DegreeComponents

/-!
# Concrete values of the public native tensor coordinates

Every degree of each factor is the original integer module, with zero
differential. The pairs (0,0) and (-1,1) therefore give two nonzero summands
in the actual native total degree zero. Selected projections of their sum
have independent integer values 6 and 35, and both crossed projections
vanish. No source factor is zero in any of the selected degrees.
-/

noncomputable section

set_option autoImplicit false

open CochainComplex.ModuleTensor
open scoped TensorProduct

private abbrev constantIntegers : CochainComplex (ModuleCat.{0} ℤ) ℤ where
  X _ := ModuleCat.of ℤ ℤ
  d _ _ := 0
  shape := by intros; rfl
  d_comp_d' := by intros; simp

-- The first value uses the public native inclusion; the second uses mkAt.
private def firstCell : (complexAt ℤ constantIntegers constantIntegers).X 0 :=
  (componentInclusionAt ℤ constantIntegers constantIntegers 0 0).hom
    ((2 : ℤ) ⊗ₜ[ℤ] (3 : ℤ))

private def secondCell : (complexAt ℤ constantIntegers constantIntegers).X 0 :=
  mkAt ℤ constantIntegers constantIntegers (-1) 1 0 (by decide) (5 : ℤ) (7 : ℤ)

private theorem firstCell_value :
    TensorProduct.lid ℤ ℤ
      ((tensorCellProjection ℤ constantIntegers constantIntegers 0 0 0).hom firstCell) = 6 := by
  have h : (tensorCellProjection ℤ constantIntegers constantIntegers 0 0 0).hom firstCell =
      ((2 : ℤ) ⊗ₜ[ℤ] (3 : ℤ)) :=
    tensorCellProjection_mk ℤ constantIntegers constantIntegers 0 0 0 (by decide) (2 : ℤ) (3 : ℤ)
  calc
    _ = TensorProduct.lid ℤ ℤ ((2 : ℤ) ⊗ₜ[ℤ] (3 : ℤ)) :=
      congrArg (TensorProduct.lid ℤ ℤ) h
    _ = 6 := by
      rw [TensorProduct.lid_tmul]
      decide

private theorem secondCell_value :
    TensorProduct.lid ℤ ℤ
      ((tensorCellProjection ℤ constantIntegers constantIntegers (-1) 1 0).hom secondCell) =
        35 := by
  have h : (tensorCellProjection ℤ constantIntegers constantIntegers (-1) 1 0).hom
      secondCell = ((5 : ℤ) ⊗ₜ[ℤ] (7 : ℤ)) :=
    tensorCellProjection_mk ℤ constantIntegers constantIntegers (-1) 1 0
      (by decide) (5 : ℤ) (7 : ℤ)
  calc
    _ = TensorProduct.lid ℤ ℤ ((5 : ℤ) ⊗ₜ[ℤ] (7 : ℤ)) :=
      congrArg (TensorProduct.lid ℤ ℤ) h
    _ = 35 := by
      rw [TensorProduct.lid_tmul]
      decide

private theorem firstProjection_secondCell :
    (tensorCellProjection ℤ constantIntegers constantIntegers 0 0 0).hom secondCell = 0 :=
  tensorCellProjection_mk_eq_zero ℤ constantIntegers constantIntegers
    0 0 0 (-1) 1 (by decide) (Or.inl (by decide)) (5 : ℤ) (7 : ℤ)

private theorem secondProjection_firstCell :
    (tensorCellProjection ℤ constantIntegers constantIntegers (-1) 1 0).hom firstCell = 0 :=
  tensorCellProjection_mk_eq_zero ℤ constantIntegers constantIntegers
    (-1) 1 0 0 0 (by decide) (Or.inl (by decide)) (2 : ℤ) (3 : ℤ)

-- Both actual native summands are nonzero, as witnessed by their integer values.
example : firstCell ≠ 0 ∧ secondCell ≠ 0 := by
  constructor
  · intro h
    have hvalue := firstCell_value
    simp only [h, map_zero] at hvalue
    exact (by decide : (0 : ℤ) ≠ 6) hvalue
  · intro h
    have hvalue := secondCell_value
    simp only [h, map_zero] at hvalue
    exact (by decide : (0 : ℤ) ≠ 35) hvalue

example :
    TensorProduct.lid ℤ ℤ
      ((tensorCellProjection ℤ constantIntegers constantIntegers 0 0 0).hom
        (firstCell + secondCell)) = 6 := by
  let π :=
    (tensorCellProjection ℤ constantIntegers constantIntegers 0 0 0).hom
  have hz : π secondCell = 0 := firstProjection_secondCell
  have hs : π (firstCell + secondCell) = π firstCell := by
    calc
      _ = π firstCell + π secondCell := π.map_add firstCell secondCell
      _ = π firstCell + 0 := congrArg (fun y => π firstCell + y) hz
      _ = π firstCell := add_zero _
  exact (congrArg (TensorProduct.lid ℤ ℤ) hs).trans firstCell_value

example :
    TensorProduct.lid ℤ ℤ
      ((tensorCellProjection ℤ constantIntegers constantIntegers (-1) 1 0).hom
        (firstCell + secondCell)) = 35 := by
  let π :=
    (tensorCellProjection ℤ constantIntegers constantIntegers (-1) 1 0).hom
  have hz : π firstCell = 0 := secondProjection_firstCell
  have hs : π (firstCell + secondCell) = π secondCell := by
    calc
      _ = π firstCell + π secondCell := π.map_add firstCell secondCell
      _ = 0 + π secondCell := congrArg (fun y => y + π secondCell) hz
      _ = π secondCell := zero_add _
  exact (congrArg (TensorProduct.lid ℤ ℤ) hs).trans secondCell_value

-- The original constant factors and original nonzero tensors, now placed directly
-- by the fixed-degree inclusion API in the same total degree zero.
private def firstFixedCell : (complexAt ℤ constantIntegers constantIntegers).X 0 :=
  (degreeComponentInclusionAt ℤ constantIntegers constantIntegers 0 0).hom
    ((2 : ℤ) ⊗ₜ[ℤ] (3 : ℤ))

private def secondFixedCell : (complexAt ℤ constantIntegers constantIntegers).X 0 :=
  (degreeComponentInclusionAt ℤ constantIntegers constantIntegers 0 (-1)).hom
    ((5 : ℤ) ⊗ₜ[ℤ] (7 : ℤ))

set_option backward.isDefEq.respectTransparency false in
private theorem firstFixedProjection_firstFixedCell :
    (degreeComponentProjectionAt ℤ constantIntegers constantIntegers 0 0).hom firstFixedCell =
      ((2 : ℤ) ⊗ₜ[ℤ] (3 : ℤ)) := by
  unfold firstFixedCell
  have h := congrArg
    (fun f : ModuleCat.of ℤ (ℤ ⊗[ℤ] ℤ) ⟶ ModuleCat.of ℤ (ℤ ⊗[ℤ] ℤ) =>
      f.hom ((2 : ℤ) ⊗ₜ[ℤ] (3 : ℤ)))
    (degreeComponentInclusionAt_projectionAt ℤ constantIntegers constantIntegers 0 0)
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply,
    ModuleCat.hom_id, LinearMap.id_apply] using h

set_option backward.isDefEq.respectTransparency false in
private theorem secondFixedProjection_secondFixedCell :
    (degreeComponentProjectionAt ℤ constantIntegers constantIntegers 0 (-1)).hom secondFixedCell =
      ((5 : ℤ) ⊗ₜ[ℤ] (7 : ℤ)) := by
  unfold secondFixedCell
  have h := congrArg
    (fun f : ModuleCat.of ℤ (ℤ ⊗[ℤ] ℤ) ⟶ ModuleCat.of ℤ (ℤ ⊗[ℤ] ℤ) =>
      f.hom ((5 : ℤ) ⊗ₜ[ℤ] (7 : ℤ)))
    (degreeComponentInclusionAt_projectionAt ℤ constantIntegers constantIntegers 0 (-1))
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply,
    ModuleCat.hom_id, LinearMap.id_apply] using h

set_option backward.isDefEq.respectTransparency false in
private theorem firstFixedProjection_secondFixedCell :
    (degreeComponentProjectionAt ℤ constantIntegers constantIntegers 0 0).hom secondFixedCell = 0 := by
  unfold secondFixedCell
  have h := congrArg
    (fun f : ModuleCat.of ℤ (ℤ ⊗[ℤ] ℤ) ⟶ ModuleCat.of ℤ (ℤ ⊗[ℤ] ℤ) =>
      f.hom ((5 : ℤ) ⊗ₜ[ℤ] (7 : ℤ)))
    (degreeComponentInclusionAt_other_projectionAt ℤ constantIntegers constantIntegers
      0 (-1) 0 (by decide))
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply,
    ModuleCat.hom_zero, LinearMap.zero_apply] using h

set_option backward.isDefEq.respectTransparency false in
private theorem secondFixedProjection_firstFixedCell :
    (degreeComponentProjectionAt ℤ constantIntegers constantIntegers 0 (-1)).hom firstFixedCell = 0 := by
  unfold firstFixedCell
  have h := congrArg
    (fun f : ModuleCat.of ℤ (ℤ ⊗[ℤ] ℤ) ⟶ ModuleCat.of ℤ (ℤ ⊗[ℤ] ℤ) =>
      f.hom ((2 : ℤ) ⊗ₜ[ℤ] (3 : ℤ)))
    (degreeComponentInclusionAt_other_projectionAt ℤ constantIntegers constantIntegers
      0 0 (-1) (by decide))
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply,
    ModuleCat.hom_zero, LinearMap.zero_apply] using h

private theorem firstFixedCell_value :
    TensorProduct.lid ℤ ℤ
      ((degreeComponentProjectionAt ℤ constantIntegers constantIntegers 0 0).hom
        firstFixedCell) = 6 := by
  rw [firstFixedProjection_firstFixedCell, TensorProduct.lid_tmul]
  decide

private theorem secondFixedCell_value :
    TensorProduct.lid ℤ ℤ
      ((degreeComponentProjectionAt ℤ constantIntegers constantIntegers 0 (-1)).hom
        secondFixedCell) = 35 := by
  rw [secondFixedProjection_secondFixedCell, TensorProduct.lid_tmul]
  decide

-- Both fixed-API cells are nonzero, using their independently evaluated projections.
example : firstFixedCell ≠ 0 ∧ secondFixedCell ≠ 0 := by
  constructor
  · intro h
    have hvalue := firstFixedCell_value
    simp only [h, map_zero] at hvalue
    exact (by decide : (0 : ℤ) ≠ 6) hvalue
  · intro h
    have hvalue := secondFixedCell_value
    simp only [h, map_zero] at hvalue
    exact (by decide : (0 : ℤ) ≠ 35) hvalue

example :
    TensorProduct.lid ℤ ℤ
      ((degreeComponentProjectionAt ℤ constantIntegers constantIntegers 0 0).hom
        (firstFixedCell + secondFixedCell)) = 6 := by
  let π := (degreeComponentProjectionAt ℤ constantIntegers constantIntegers 0 0).hom
  have hfirst : π firstFixedCell = ((2 : ℤ) ⊗ₜ[ℤ] (3 : ℤ)) := firstFixedProjection_firstFixedCell
  have hsecond : π secondFixedCell = 0 := firstFixedProjection_secondFixedCell
  have hs : π (firstFixedCell + secondFixedCell) = ((2 : ℤ) ⊗ₜ[ℤ] (3 : ℤ)) := by
    rw [π.map_add, hfirst, hsecond, add_zero]
  calc
    _ = TensorProduct.lid ℤ ℤ ((2 : ℤ) ⊗ₜ[ℤ] (3 : ℤ)) :=
      congrArg (TensorProduct.lid ℤ ℤ) hs
    _ = 6 := by
      rw [TensorProduct.lid_tmul]
      decide

example :
    TensorProduct.lid ℤ ℤ
      ((degreeComponentProjectionAt ℤ constantIntegers constantIntegers 0 (-1)).hom
        (firstFixedCell + secondFixedCell)) = 35 := by
  let π := (degreeComponentProjectionAt ℤ constantIntegers constantIntegers 0 (-1)).hom
  have hfirst : π firstFixedCell = 0 := secondFixedProjection_firstFixedCell
  have hsecond : π secondFixedCell = ((5 : ℤ) ⊗ₜ[ℤ] (7 : ℤ)) := secondFixedProjection_secondFixedCell
  have hs : π (firstFixedCell + secondFixedCell) = ((5 : ℤ) ⊗ₜ[ℤ] (7 : ℤ)) := by
    rw [π.map_add, hfirst, hsecond, zero_add]
  calc
    _ = TensorProduct.lid ℤ ℤ ((5 : ℤ) ⊗ₜ[ℤ] (7 : ℤ)) :=
      congrArg (TensorProduct.lid ℤ ℤ) hs
    _ = 35 := by
      rw [TensorProduct.lid_tmul]
      decide
