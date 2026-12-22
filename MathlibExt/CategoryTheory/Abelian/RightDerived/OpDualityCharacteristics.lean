/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.InjectiveBifunctorExactness

/-!
# Coefficient naturality of the native right/op comparison

The existing right-derived comparison with opposite left derivation commutes
with natural transformations of additive functors. The two computations use
the same actual injective resolution and its opposite projective resolution.
Naturality of native homology op-duality identifies the middle square.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v uD vD

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] [Abelian C] [HasInjectiveResolutions C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {F G : C ⥤ D} [F.Additive] [G.Additive]

/-- The existing right/op comparison preserves the original coefficient map. -/
@[reassoc]
theorem rightDerivedOpIsoApp_coefficient (α : F ⟶ G) (n : ℕ) (X : C) :
    (NatTrans.rightDerived α n).app X ≫ (G.rightDerivedOpIsoApp n X).hom =
      (F.rightDerivedOpIsoApp n X).hom ≫
        ((NatTrans.leftDerived α.op n).app (op X)).unop := by
  let I := injectiveResolution X
  let P := injectiveResolutionOpProj I
  let aF := (I.isoRightDerivedObj F n).hom
  let aG := (I.isoRightDerivedObj G n).hom
  let KF := (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex
  let KG := (G.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex
  let bF := (KF.homologyOp n).hom.unop
  let bG := (KG.homologyOp n).hom.unop
  let cF := (P.isoLeftDerivedObj F.op n).hom.unop
  let cG := (P.isoLeftDerivedObj G.op n).hom.unop
  let m := (α.mapHomologicalComplex (ComplexShape.up ℕ)).app I.cocomplex
  let p := (α.op.mapHomologicalComplex (ComplexShape.down ℕ)).app P.complex
  let Hm := HomologicalComplex.homologyMap m n
  let Hp := (HomologicalComplex.homologyMap p n).unop
  let Rα := (NatTrans.rightDerived α n).app X
  let Lα := ((NatTrans.leftDerived α.op n).app (op X)).unop
  have hA : Rα ≫ aG = aF ≫ Hm := by
    rw [InjectiveResolution.rightDerived_app_eq α I n]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hB : bF ≫ Hp = Hm ≫ bG := by
    have h := congrArg Quiver.Hom.unop (HomologicalComplex.homologyOp_hom_naturality m n)
    simpa only [unop_comp, Quiver.Hom.unop_op] using h
  have hC : cF ≫ Lα = Hp ≫ cG := by
    have h : (NatTrans.leftDerived α.op n).app (op X) ≫ (P.isoLeftDerivedObj F.op n).hom =
        (P.isoLeftDerivedObj G.op n).hom ≫ HomologicalComplex.homologyMap p n := by
      rw [ProjectiveResolution.leftDerived_app_eq α.op P n]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    simpa only [unop_comp] using congrArg Quiver.Hom.unop h
  have sA : CommSq aF Rα Hm aG := ⟨hA.symm⟩
  have sB : CommSq bF Hm Hp bG := ⟨hB⟩
  have sC : CommSq cF Hp Lα cG := ⟨hC⟩
  change Rα ≫ (aG ≫ bG ≫ cG) = (aF ≫ bF ≫ cF) ≫ Lα
  exact (sA.horiz_comp (sB.horiz_comp sC)).w.symm

/-- The existing opposite comparison can be computed with any supplied actual
injective resolution, retaining its native augmentation and computing maps. -/
theorem rightDerivedOpIsoApp_eq_of_resolution (F : C ⥤ D) [F.Additive]
    {X : C} (I : InjectiveResolution X) (n : ℕ) :
    F.rightDerivedOpIsoApp n X =
      I.isoRightDerivedObj F n ≪≫
        (((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex).homologyOp n).unop ≪≫
          ((injectiveResolutionOpProj I).isoLeftDerivedObj F.op n).unop := by
  apply Iso.ext
  let I₀ := injectiveResolution X
  let P₀ := injectiveResolutionOpProj I₀
  let P := injectiveResolutionOpProj I
  let d : I₀.cocomplex ⟶ I.cocomplex := InjectiveResolution.desc (𝟙 X) I I₀
  have hd : I₀.ι.f 0 ≫ d.f 0 = (𝟙 X) ≫ I.ι.f 0 :=
    InjectiveResolution.desc_commutes_zero (𝟙 X) I I₀
  let p : P.complex ⟶ P₀.complex :=
    (HomologicalComplex.opFunctor C (ComplexShape.up ℕ)).map d.op
  have hp : p.f 0 ≫ P₀.π.f 0 = P.π.f 0 ≫ (𝟙 X).op := by
    change (d.f 0).op ≫ ((I₀.ι.f 0).op ≫ 𝟙 (op X)) =
      ((I.ι.f 0).op ≫ 𝟙 (op X)) ≫ (𝟙 X).op
    simp only [Category.comp_id]
    change (I₀.ι.f 0 ≫ d.f 0).op = (I.ι.f 0).op
    exact congrArg Quiver.Hom.op (hd.trans (Category.id_comp _))
  let a₀ := (I₀.isoRightDerivedObj F n).hom
  let a := (I.isoRightDerivedObj F n).hom
  let K₀ := (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I₀.cocomplex
  let K := (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex
  let b₀ := (K₀.homologyOp n).hom.unop
  let b := (K.homologyOp n).hom.unop
  let c₀ := (P₀.isoLeftDerivedObj F.op n).hom.unop
  let c := (P.isoLeftDerivedObj F.op n).hom.unop
  let Hm := HomologicalComplex.homologyMap
    ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map d) n
  let Hp := (HomologicalComplex.homologyMap
    ((F.op.mapHomologicalComplex (ComplexShape.down ℕ)).map p) n).unop
  let R := (F.rightDerived n).map (𝟙 X)
  let L := (F.op.leftDerived n).unop.map (𝟙 X)
  have hA : R ≫ a = a₀ ≫ Hm :=
    InjectiveResolution.isoRightDerivedObj_hom_naturality (𝟙 X) I₀ I d hd F n
  have hB : b₀ ≫ Hp = Hm ≫ b := by
    simpa only [unop_comp, Quiver.Hom.unop_op] using
      congrArg Quiver.Hom.unop (HomologicalComplex.homologyOp_hom_naturality
        ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map d) n)
  have hC : c₀ ≫ L = Hp ≫ c := by
    simpa only [unop_comp] using congrArg Quiver.Hom.unop
      (ProjectiveResolution.isoLeftDerivedObj_hom_naturality (𝟙 X).op P P₀ p hp F.op n)
  have sA : CommSq a₀ R Hm a := ⟨hA.symm⟩
  have sB : CommSq b₀ Hm Hp b := ⟨hB⟩
  have sC : CommSq c₀ Hp L c := ⟨hC⟩
  have h := (sA.horiz_comp (sB.horiz_comp sC)).w
  change (a₀ ≫ b₀ ≫ c₀) = (a ≫ b ≫ c)
  simpa only [Functor.map_id, Category.comp_id, Category.id_comp] using h

end CategoryTheory.Functor
