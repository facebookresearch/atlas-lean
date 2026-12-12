/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.OpDualityCharacteristics
public import MathlibExt.Algebra.Homology.HomologicalComplex.HomologyOppositeCoordinates

/-!
# Degree-zero unit of the right/op comparison

The native right-derived unit, followed by the existing opposite comparison,
is the unop of the native left-derived augmentation. The equation is
characterized by the original injective augmentation in degree zero, through
the actual opposite cycles and homology quotient maps.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex

universe u v uD vD

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] [Abelian C] [HasInjectiveResolutions C]
  {D : Type uD} [Category.{vD} D] [Abelian D]

/-- The right-derived unit is the opposite left-derived augmentation under the
native comparison, with its original degree-zero normalization. -/
@[reassoc]
theorem rightDerivedOpIsoApp_unit (F : C ⥤ D) [F.Additive] (X : C) :
    F.toRightDerivedZero.app X ≫ (F.rightDerivedOpIsoApp 0 X).hom =
      (F.op.fromLeftDerivedZero.app (op X)).unop := by
  let I := injectiveResolution X
  let P := injectiveResolutionOpProj I
  let K := (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex
  let L := (F.op.mapHomologicalComplex (ComplexShape.down ℕ)).obj P.complex
  let a := I.isoRightDerivedObj F 0
  let b := (K.homologyOp 0).unop
  let q := (P.isoLeftDerivedObj F.op 0).unop
  have hR := I.toRightDerivedZero_eq F
  change F.toRightDerivedZero.app X = I.toRightDerivedZero' F ≫ K.homologyπ 0 ≫ a.inv at hR
  have hL := congrArg Quiver.Hom.unop (P.fromLeftDerivedZero_eq F.op)
  simp only [unop_comp] at hL
  change (F.op.fromLeftDerivedZero.app (op X)).unop =
    (P.fromLeftDerivedZero' F.op).unop ≫ (L.homologyι 0).unop ≫ q.hom at hL
  have hB : b.hom ≫ (L.homologyπ 0).unop =
      K.homologyι 0 ≫ (K.cyclesOpIso 0).hom.unop := by
    simpa only [unop_comp, Quiver.Hom.unop_op] using
      congrArg Quiver.Hom.unop (homologyOp_homologyπ K 0)
  have hC : K.pOpcycles 0 ≫ (K.cyclesOpIso 0).hom.unop = (L.iCycles 0).unop := by
    simpa only [unop_comp, Quiver.Hom.unop_op] using
      congrArg Quiver.Hom.unop (cyclesOpIso_hom_pOpcycles K 0)
  have hπ : (L.homologyι 0).unop ≫ (L.homologyπ 0).unop =
      (L.pOpcycles 0).unop ≫ (L.iCycles 0).unop := by
    simpa only [unop_comp] using congrArg Quiver.Hom.unop (homology_π_ι L 0)
  have hp₀ : P.π.f 0 = (I.ι.f 0).op := by
    change (I.ι.f 0).op ≫ (single₀OpIso X).hom.f 0 = (I.ι.f 0).op
    rw [single₀OpIso_hom_f_zero, Category.comp_id]
  have hP := congrArg Quiver.Hom.unop (P.pOpcycles_comp_fromLeftDerivedZero' F.op)
  simp only [unop_comp] at hP
  rw [hp₀] at hP
  change (P.fromLeftDerivedZero' F.op).unop ≫ (L.pOpcycles 0).unop =
    F.map (I.ι.f 0) at hP
  have hR' : (F.toRightDerivedZero.app X ≫ (a.hom ≫ b.hom ≫ q.hom)) ≫
      (q.inv ≫ (L.homologyπ 0).unop) = F.map (I.ι.f 0) ≫ (L.iCycles 0).unop := by
    rw [hR]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc]
    rw [hB, homology_π_ι_assoc, InjectiveResolution.toRightDerivedZero'_comp_iCycles_assoc, hC]
  have hL' : (F.op.fromLeftDerivedZero.app (op X)).unop ≫
      (q.inv ≫ (L.homologyπ 0).unop) = F.map (I.ι.f 0) ≫ (L.iCycles 0).unop := by
    rw [hL]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [hπ, ← Category.assoc, hP]
  apply (cancel_mono (q.inv ≫ (L.homologyπ 0).unop)).1
  change (F.toRightDerivedZero.app X ≫ (a.hom ≫ b.hom ≫ q.hom)) ≫
      (q.inv ≫ (L.homologyπ 0).unop) =
    (F.op.fromLeftDerivedZero.app (op X)).unop ≫ (q.inv ≫ (L.homologyπ 0).unop)
  exact hR'.trans hL'.symm

end CategoryTheory.Functor
