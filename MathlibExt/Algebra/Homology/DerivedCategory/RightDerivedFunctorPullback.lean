/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions adapted from AxiomMath/Stacks, licensed under Apache 2.0.

Source file: StacksFrontier/AlgebraicGeometry/EtaleCohomology/DerivedEtale.lean
Repository: https://github.com/AxiomMath/Stacks
Revision: ea58435651f8d008abd1b5ec5e534e75a56957bb
License: Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Modifications: descend a comparison along an exact functor from a universal
source unit, without requiring the source coefficient functor to be exact.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.CategoryTheory.Functor.Derived.RightDerived

/-!
# Right-derived comparisons along an exact functor

A comparison `τ : F ⟶ G ⋙ H`, with `G` exact, and a unit for the target
functor induce a unit on the source homotopy category. A universal unit
for `RF` then descends this comparison to `RF ⟶ G.mapDerivedCategory ⋙ RH`.
The construction uses the action of the exact functor `G`, its factorization
isomorphism, and right-derived descent. The source functor `F` is additive.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Functor

universe uC vC uD vD uE vE wC wD wE

namespace CategoryTheory.Functor

variable {C : Type uC} {D : Type uD} {E : Type uE}
  [Category.{vC} C] [Category.{vD} D] [Category.{vE} E]
  [Abelian C] [Abelian D] [Abelian E]
  [HasDerivedCategory.{wC} C] [HasDerivedCategory.{wD} D] [HasDerivedCategory.{wE} E]
  (F : C ⥤ E) [F.Additive] (G : C ⥤ D) [G.Additive]
  [Limits.PreservesFiniteLimits G] [Limits.PreservesFiniteColimits G]
  (H : D ⥤ E) [H.Additive]
  (RH : DerivedCategory D ⥤ DerivedCategory E)
  (ηH : H.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶
    DerivedCategory.Qh ⋙ RH)

/-- The coefficient transformation `τ : F ⟶ G ⋙ H` and the target unit
`ηH` induce a transformation from `F.mapHomotopyCategory ⋙ Qh` to
`Qh ⋙ G.mapDerivedCategory ⋙ RH`. -/
def exactDerivedDescUnit (τ : F ⟶ G ⋙ H) :
    F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶
      DerivedCategory.Qh ⋙ G.mapDerivedCategory ⋙ RH :=
  whiskerRight
      (τ.mapHomotopyCategory (ComplexShape.up ℤ) ≫
        (mapHomotopyCategoryCompIso (Iso.refl (G ⋙ H)) (ComplexShape.up ℤ)).inv)
      DerivedCategory.Qh ≫
    (Functor.associator _ _ _).hom ≫
    whiskerLeft (G.mapHomotopyCategory (ComplexShape.up ℤ)) ηH ≫
    (Functor.associator _ _ _).inv ≫
    whiskerRight G.mapDerivedCategoryFactorsh.inv RH ≫
    (Functor.associator _ _ _).hom

/-- At a complex `K`, the induced unit is the image of the coefficient
map, followed by `ηH` at `G(K)` and the exact-functor factorization map. -/
theorem exactDerivedDescUnit_app (τ : F ⟶ G ⋙ H)
    (K : HomotopyCategory C (ComplexShape.up ℤ)) :
    (exactDerivedDescUnit F G H RH ηH τ).app K =
      DerivedCategory.Qh.map
          ((τ.mapHomotopyCategory (ComplexShape.up ℤ) ≫
            (mapHomotopyCategoryCompIso (Iso.refl (G ⋙ H))
              (ComplexShape.up ℤ)).inv).app K) ≫
        ηH.app ((G.mapHomotopyCategory (ComplexShape.up ℤ)).obj K) ≫
          RH.map (G.mapDerivedCategoryFactorsh.inv.app K) := by
  simp only [exactDerivedDescUnit, NatTrans.comp_app,
    Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.associator_hom_app, Functor.associator_inv_app,
    Category.id_comp, Category.comp_id]

/-- Postcomposing the target unit by `θ : RH ⟶ RH′` postcomposes the
induced unit by `Qh`-whiskering of `G.mapDerivedCategory ⋙ θ`. -/
theorem exactDerivedDescUnit_postcomp
    (RH' : DerivedCategory D ⥤ DerivedCategory E) (θ : RH ⟶ RH')
    (τ : F ⟶ G ⋙ H) :
    exactDerivedDescUnit F G H RH'
        (ηH ≫ whiskerLeft DerivedCategory.Qh θ) τ =
      exactDerivedDescUnit F G H RH ηH τ ≫
        whiskerLeft DerivedCategory.Qh (whiskerLeft G.mapDerivedCategory θ) := by
  ext K
  simp only [exactDerivedDescUnit_app, NatTrans.comp_app,
    Functor.whiskerLeft_app, Category.assoc]
  exact congrArg
    (fun z => DerivedCategory.Qh.map
        ((τ.mapHomotopyCategory (ComplexShape.up ℤ) ≫
          (mapHomotopyCategoryCompIso (Iso.refl (G ⋙ H))
            (ComplexShape.up ℤ)).inv).app K) ≫
      ηH.app ((G.mapHomotopyCategory (ComplexShape.up ℤ)).obj K) ≫ z)
    (θ.naturality (G.mapDerivedCategoryFactorsh.inv.app K)).symm

/-- Precomposing `τ` by `σ : F′ ⟶ F` precomposes its induced unit
by the transformation on complexes induced by `σ`. -/
theorem exactDerivedDescUnit_precomp
    (F' : C ⥤ E) [F'.Additive] (σ : F' ⟶ F) (τ : F ⟶ G ⋙ H) :
    exactDerivedDescUnit F' G H RH ηH (σ ≫ τ) =
      whiskerRight (σ.mapHomotopyCategory (ComplexShape.up ℤ)) DerivedCategory.Qh ≫
        exactDerivedDescUnit F G H RH ηH τ := by
  simp only [exactDerivedDescUnit, NatTrans.mapHomotopyCategory_comp,
    Functor.whiskerRight_comp, Category.assoc]

variable (RF : DerivedCategory C ⥤ DerivedCategory E)
  (ηF : F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶
    DerivedCategory.Qh ⋙ RF)
  [RF.IsRightDerivedFunctor ηF (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))]

/-- For exact `G` and `τ : F ⟶ G ⋙ H`, the universal source unit induces
a comparison `RF ⟶ G.mapDerivedCategory ⋙ RH`. It is characterized by
factorization of `ηF` through the coefficient map and target unit. -/
def exactDerivedDesc (τ : F ⟶ G ⋙ H) :
    RF ⟶ G.mapDerivedCategory ⋙ RH :=
  RF.rightDerivedDesc ηF (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))
    (G.mapDerivedCategory ⋙ RH) (exactDerivedDescUnit F G H RH ηH τ)

/-- The source unit `ηF` followed by `Qh`-whiskering of the descended
comparison equals the unit induced by `τ` and `ηH`. -/
@[reassoc]
theorem exactDerivedDesc_fac (τ : F ⟶ G ⋙ H) :
    ηF ≫ whiskerLeft DerivedCategory.Qh
        (exactDerivedDesc F G H RH ηH RF ηF τ) =
      exactDerivedDescUnit F G H RH ηH τ :=
  RF.rightDerived_fac ηF (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))
    (G.mapDerivedCategory ⋙ RH) (exactDerivedDescUnit F G H RH ηH τ)

/-- At each complex, the source unit followed by the comparison equals
the coefficient map followed by the target unit and factorization isomorphism. -/
@[reassoc]
theorem exactDerivedDesc_fac_app (τ : F ⟶ G ⋙ H)
    (K : HomotopyCategory C (ComplexShape.up ℤ)) :
    ηF.app K ≫ (exactDerivedDesc F G H RH ηH RF ηF τ).app
        (DerivedCategory.Qh.obj K) =
      DerivedCategory.Qh.map
          ((τ.mapHomotopyCategory (ComplexShape.up ℤ) ≫
            (mapHomotopyCategoryCompIso (Iso.refl (G ⋙ H))
              (ComplexShape.up ℤ)).inv).app K) ≫
        ηH.app ((G.mapHomotopyCategory (ComplexShape.up ℤ)).obj K) ≫
          RH.map (G.mapDerivedCategoryFactorsh.inv.app K) :=
  (RF.rightDerived_fac_app ηF (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))
    (G.mapDerivedCategory ⋙ RH) (exactDerivedDescUnit F G H RH ηH τ) K).trans
      (exactDerivedDescUnit_app F G H RH ηH τ K)

/-- A comparison `β : RF ⟶ G.mapDerivedCategory ⋙ RH` which has the same
factorization through `ηF` equals the descended comparison. -/
theorem exactDerivedDesc_unique (τ : F ⟶ G ⋙ H)
    (β : RF ⟶ G.mapDerivedCategory ⋙ RH)
    (hβ : ηF ≫ whiskerLeft DerivedCategory.Qh β =
      exactDerivedDescUnit F G H RH ηH τ) :
    β = exactDerivedDesc F G H RH ηH RF ηF τ :=
  RF.rightDerived_ext ηF (HomotopyCategory.quasiIso C (ComplexShape.up ℤ)) _ _ _
    (hβ.trans (exactDerivedDesc_fac F G H RH ηH RF ηF τ).symm)

/-- For a morphism `f : K ⟶ K′` of derived objects, the comparison
commutes with `RF.map f` and `(G.mapDerivedCategory ⋙ RH).map f`. -/
@[reassoc]
theorem exactDerivedDesc_naturality (τ : F ⟶ G ⋙ H)
    {K K' : DerivedCategory C} (f : K ⟶ K') :
    RF.map f ≫ (exactDerivedDesc F G H RH ηH RF ηF τ).app K' =
      (exactDerivedDesc F G H RH ηH RF ηF τ).app K ≫
        (G.mapDerivedCategory ⋙ RH).map f :=
  (exactDerivedDesc F G H RH ηH RF ηF τ).naturality f

/-- The derived transformation induced by `σ : F′ ⟶ F`, followed by the
comparison for `τ`, equals the comparison for `σ ≫ τ`. -/
@[reassoc]
theorem exactDerivedDesc_precomp
    (F' : C ⥤ E) [F'.Additive]
    (RF' : DerivedCategory C ⥤ DerivedCategory E)
    (ηF' : F'.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶
      DerivedCategory.Qh ⋙ RF')
    [RF'.IsRightDerivedFunctor ηF' (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))]
    (σ : F' ⟶ F) (τ : F ⟶ G ⋙ H) :
    rightDerivedNatTrans RF' RF ηF' ηF
        (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))
        (whiskerRight (σ.mapHomotopyCategory (ComplexShape.up ℤ)) DerivedCategory.Qh) ≫
      exactDerivedDesc F G H RH ηH RF ηF τ =
    exactDerivedDesc F' G H RH ηH RF' ηF' (σ ≫ τ) := by
  apply RF'.rightDerived_ext ηF'
    (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))
  rw [Functor.whiskerLeft_comp, ← Category.assoc, rightDerivedNatTrans_fac,
    Category.assoc, exactDerivedDesc_fac, exactDerivedDesc_fac]
  exact (exactDerivedDescUnit_precomp F G H RH ηH F' σ τ).symm

/-- The comparison followed by `G.mapDerivedCategory`-whiskering of
`θ : RH ⟶ RH′` equals the comparison formed with the postcomposed target unit. -/
@[reassoc]
theorem exactDerivedDesc_postcomp
    (RH' : DerivedCategory D ⥤ DerivedCategory E) (θ : RH ⟶ RH')
    (τ : F ⟶ G ⋙ H) :
    exactDerivedDesc F G H RH ηH RF ηF τ ≫
        whiskerLeft G.mapDerivedCategory θ =
      exactDerivedDesc F G H RH'
        (ηH ≫ whiskerLeft DerivedCategory.Qh θ) RF ηF τ := by
  apply RF.rightDerived_ext ηF (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))
  rw [Functor.whiskerLeft_comp, ← Category.assoc, exactDerivedDesc_fac,
    exactDerivedDesc_fac]
  exact (exactDerivedDescUnit_postcomp F G H RH ηH RH' θ τ).symm

/-- Postcomposing the target unit by the identity of `RH` leaves the
descended comparison unchanged. -/
theorem exactDerivedDesc_postcomp_id (τ : F ⟶ G ⋙ H) :
    exactDerivedDesc F G H RH
        (ηH ≫ whiskerLeft DerivedCategory.Qh (𝟙 RH)) RF ηF τ =
      exactDerivedDesc F G H RH ηH RF ηF τ := by
  simp only [Functor.whiskerLeft_id', Category.comp_id]

/-- Successive postcomposition by `θ : RH ⟶ RH′` and `κ : RH′ ⟶ RH″`
equals postcomposition by their composite. -/
theorem exactDerivedDesc_postcomp_comp
    (RH' RH'' : DerivedCategory D ⥤ DerivedCategory E)
    (θ : RH ⟶ RH') (κ : RH' ⟶ RH'') (τ : F ⟶ G ⋙ H) :
    exactDerivedDesc F G H RH ηH RF ηF τ ≫
        whiskerLeft G.mapDerivedCategory θ ≫ whiskerLeft G.mapDerivedCategory κ =
      exactDerivedDesc F G H RH''
        (ηH ≫ whiskerLeft DerivedCategory.Qh θ ≫
          whiskerLeft DerivedCategory.Qh κ) RF ηF τ := by
  rw [← Category.assoc, exactDerivedDesc_postcomp,
    exactDerivedDesc_postcomp, Category.assoc]

end CategoryTheory.Functor
