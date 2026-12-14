/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.OpDuality

/-!
# Coefficient naturality of the original opposite-derived comparison

The existing right-derived/opposite-left-derived comparison also commutes
with arbitrary transformations between additive coefficient functors.
The square uses the original injective resolution, its opposite projective
resolution and native homology-op naturality. No exactness or invertibility
of the coefficient transformation is assumed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory.Limits HomologicalComplex Opposite

universe u₁ u₂ v₁ v₂

namespace CategoryTheory.Functor

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] [HasInjectiveResolutions C]
  [HasProjectiveResolutions Cᵒᵖ]
  {D : Type u₂} [Category.{v₂} D] [Abelian D]
  {F G : C ⥤ D} [F.Additive] [G.Additive]

/-- The original opposite-derived component intertwines the actual coefficient maps. -/
@[reassoc]
theorem rightDerivedOpIsoApp_coefficient_naturality (α : F ⟶ G) (n : ℕ) (X : C) :
    (NatTrans.rightDerived α n).app X ≫ (G.rightDerivedOpIsoApp n X).hom =
      (F.rightDerivedOpIsoApp n X).hom ≫ (NatTrans.leftDerived α.op n).unop.app X := by
  let J := injectiveResolution X
  let P := injectiveResolutionOpProj J
  let KF := (F.mapHomologicalComplex (.up ℕ)).obj J.cocomplex
  let KG := (G.mapHomologicalComplex (.up ℕ)).obj J.cocomplex
  let φ : KF ⟶ KG := (NatTrans.mapHomologicalComplex α (.up ℕ)).app J.cocomplex
  let aF := (J.isoRightDerivedObj F n).hom
  let aG := (J.isoRightDerivedObj G n).hom
  let bF := (KF.homologyOp n).hom.unop
  let bG := (KG.homologyOp n).hom.unop
  let cF := (P.isoLeftDerivedObj F.op n).hom.unop
  let cG := (P.isoLeftDerivedObj G.op n).hom.unop
  let Hmap := homologyMap φ n
  let Nmap := (homologyMap
    ((NatTrans.mapHomologicalComplex α.op (.down ℕ)).app P.complex) n).unop
  have hA : (NatTrans.rightDerived α n).app X ≫ aG = aF ≫ Hmap := by
    rw [InjectiveResolution.rightDerived_app_eq α J n]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hB := congrArg Quiver.Hom.unop (homologyOp_hom_naturality φ n)
  simp only [unop_comp] at hB
  have hC₀ : (NatTrans.leftDerived α.op n).app (op X) ≫
        (P.isoLeftDerivedObj F.op n).hom =
      (P.isoLeftDerivedObj G.op n).hom ≫
        homologyMap ((NatTrans.mapHomologicalComplex α.op (.down ℕ)).app P.complex) n := by
    rw [ProjectiveResolution.leftDerived_app_eq α.op P n]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hC := congrArg Quiver.Hom.unop hC₀
  simp only [unop_comp] at hC
  have sA : CommSq aF ((NatTrans.rightDerived α n).app X) Hmap aG := ⟨hA.symm⟩
  have sB : CommSq bF Hmap Nmap bG := ⟨hB⟩
  have sC : CommSq cF Nmap ((NatTrans.leftDerived α.op n).unop.app X) cG := ⟨hC⟩
  change (NatTrans.rightDerived α n).app X ≫ (aG ≫ bG ≫ cG) =
    (aF ≫ bF ≫ cF) ≫ (NatTrans.leftDerived α.op n).unop.app X
  exact (sA.horiz_comp (sB.horiz_comp sC)).w.symm

/-- The whole natural transformation square retains the original comparison NatIsos. -/
theorem rightDerivedOpIso_coefficient_naturality (α : F ⟶ G) (n : ℕ) :
    NatTrans.rightDerived α n ≫ (G.rightDerivedOpIso n).hom =
      (F.rightDerivedOpIso n).hom ≫ (NatTrans.leftDerived α.op n).unop := by
  apply NatTrans.ext
  funext X
  exact rightDerivedOpIsoApp_coefficient_naturality α n X

end CategoryTheory.Functor
