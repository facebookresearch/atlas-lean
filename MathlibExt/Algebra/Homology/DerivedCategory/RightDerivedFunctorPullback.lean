/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions adapted from AxiomMath/Stacks, licensed under Apache 2.0.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.CategoryTheory.Functor.Derived.RightDerived

/-!
# Right-derived comparisons along an exact functor

A raw comparison `τ : F ⟶ G ⋙ H`, with `G` exact, and a unit for the target
functor induce a unit on the source homotopy category. A genuine universal unit
for `RF` then descends this comparison to `RF ⟶ G.mapDerivedCategory ⋙ RH`.
The construction uses the native action of the exact functor `G`, its actual
factorization isomorphism, and right-derived descent. Exactness of `F` is not
required.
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

/-- The degreewise raw map followed by the target unit, transported through the
native derived action of the exact functor. -/
def rightDerivedFunctorPullbackUnit (τ : F ⟶ G ⋙ H) :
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

/-- On the homotopy category the comparison is the literal raw coefficient
map, followed by the actual target unit and exact-functor factorization. -/
theorem rightDerivedFunctorPullbackUnit_app (τ : F ⟶ G ⋙ H)
    (K : HomotopyCategory C (ComplexShape.up ℤ)) :
    (rightDerivedFunctorPullbackUnit F G H RH ηH τ).app K =
      DerivedCategory.Qh.map
          ((τ.mapHomotopyCategory (ComplexShape.up ℤ) ≫
            (mapHomotopyCategoryCompIso (Iso.refl (G ⋙ H))
              (ComplexShape.up ℤ)).inv).app K) ≫
        ηH.app ((G.mapHomotopyCategory (ComplexShape.up ℤ)).obj K) ≫
          RH.map (G.mapDerivedCategoryFactorsh.inv.app K) := by
  simp only [rightDerivedFunctorPullbackUnit, NatTrans.comp_app,
    Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.associator_hom_app, Functor.associator_inv_app,
    Category.id_comp, Category.comp_id]

/-- Postcomposing an actual target unit by a natural transformation
postcomposes the induced source unit by its exact-functor whiskering. -/
theorem rightDerivedFunctorPullbackUnit_postcomp
    (RH' : DerivedCategory D ⥤ DerivedCategory E) (θ : RH ⟶ RH')
    (τ : F ⟶ G ⋙ H) :
    rightDerivedFunctorPullbackUnit F G H RH'
        (ηH ≫ whiskerLeft DerivedCategory.Qh θ) τ =
      rightDerivedFunctorPullbackUnit F G H RH ηH τ ≫
        whiskerLeft DerivedCategory.Qh (whiskerLeft G.mapDerivedCategory θ) := by
  ext K
  simp only [rightDerivedFunctorPullbackUnit_app, NatTrans.comp_app,
    Functor.whiskerLeft_app, Category.assoc]
  exact congrArg
    (fun z => DerivedCategory.Qh.map
        ((τ.mapHomotopyCategory (ComplexShape.up ℤ) ≫
          (mapHomotopyCategoryCompIso (Iso.refl (G ⋙ H))
            (ComplexShape.up ℤ)).inv).app K) ≫
      ηH.app ((G.mapHomotopyCategory (ComplexShape.up ℤ)).obj K) ≫ z)
    (θ.naturality (G.mapDerivedCategoryFactorsh.inv.app K)).symm

/-- Precomposing the raw coefficient comparison precomposes its induced unit
by the native degreewise coefficient map. -/
theorem rightDerivedFunctorPullbackUnit_precomp
    (F' : C ⥤ E) [F'.Additive] (σ : F' ⟶ F) (τ : F ⟶ G ⋙ H) :
    rightDerivedFunctorPullbackUnit F' G H RH ηH (σ ≫ τ) =
      whiskerRight (σ.mapHomotopyCategory (ComplexShape.up ℤ)) DerivedCategory.Qh ≫
        rightDerivedFunctorPullbackUnit F G H RH ηH τ := by
  simp only [rightDerivedFunctorPullbackUnit, NatTrans.mapHomotopyCategory_comp,
    Functor.whiskerRight_comp, Category.assoc]

variable (RF : DerivedCategory C ⥤ DerivedCategory E)
  (ηF : F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶
    DerivedCategory.Qh ⋙ RF)
  [RF.IsRightDerivedFunctor ηF (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))]

/-- Native right-derived descent gives the pullback comparison from the genuine
source unit. No comparison isomorphism is supplied as an input. -/
def rightDerivedFunctorPullback (τ : F ⟶ G ⋙ H) :
    RF ⟶ G.mapDerivedCategory ⋙ RH :=
  RF.rightDerivedDesc ηF (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))
    (G.mapDerivedCategory ⋙ RH) (rightDerivedFunctorPullbackUnit F G H RH ηH τ)

/-- The descended comparison factors the actual source unit through the raw map
and the actual target unit. -/
@[reassoc]
theorem rightDerivedFunctorPullback_fac (τ : F ⟶ G ⋙ H) :
    ηF ≫ whiskerLeft DerivedCategory.Qh
        (rightDerivedFunctorPullback F G H RH ηH RF ηF τ) =
      rightDerivedFunctorPullbackUnit F G H RH ηH τ :=
  RF.rightDerived_fac ηF (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))
    (G.mapDerivedCategory ⋙ RH) (rightDerivedFunctorPullbackUnit F G H RH ηH τ)

/-- The factorization on an individual complex uses the literal native maps. -/
@[reassoc]
theorem rightDerivedFunctorPullback_fac_app (τ : F ⟶ G ⋙ H)
    (K : HomotopyCategory C (ComplexShape.up ℤ)) :
    ηF.app K ≫ (rightDerivedFunctorPullback F G H RH ηH RF ηF τ).app
        (DerivedCategory.Qh.obj K) =
      DerivedCategory.Qh.map
          ((τ.mapHomotopyCategory (ComplexShape.up ℤ) ≫
            (mapHomotopyCategoryCompIso (Iso.refl (G ⋙ H))
              (ComplexShape.up ℤ)).inv).app K) ≫
        ηH.app ((G.mapHomotopyCategory (ComplexShape.up ℤ)).obj K) ≫
          RH.map (G.mapDerivedCategoryFactorsh.inv.app K) :=
  (RF.rightDerived_fac_app ηF (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))
    (G.mapDerivedCategory ⋙ RH) (rightDerivedFunctorPullbackUnit F G H RH ηH τ) K).trans
      (rightDerivedFunctorPullbackUnit_app F G H RH ηH τ K)

/-- The genuine source universal property makes the unit-preserving comparison
unique. The hypothesis is its raw unit factorization. -/
theorem rightDerivedFunctorPullback_unique (τ : F ⟶ G ⋙ H)
    (β : RF ⟶ G.mapDerivedCategory ⋙ RH)
    (hβ : ηF ≫ whiskerLeft DerivedCategory.Qh β =
      rightDerivedFunctorPullbackUnit F G H RH ηH τ) :
    β = rightDerivedFunctorPullback F G H RH ηH RF ηF τ :=
  RF.rightDerived_ext ηF (HomotopyCategory.quasiIso C (ComplexShape.up ℤ)) _ _ _
    (hβ.trans (rightDerivedFunctorPullback_fac F G H RH ηH RF ηF τ).symm)

/-- Naturality is with respect to actual morphisms of derived objects. -/
@[reassoc]
theorem rightDerivedFunctorPullback_naturality (τ : F ⟶ G ⋙ H)
    {K K' : DerivedCategory C} (f : K ⟶ K') :
    RF.map f ≫ (rightDerivedFunctorPullback F G H RH ηH RF ηF τ).app K' =
      (rightDerivedFunctorPullback F G H RH ηH RF ηF τ).app K ≫
        (G.mapDerivedCategory ⋙ RH).map f :=
  (rightDerivedFunctorPullback F G H RH ηH RF ηF τ).naturality f

/-- The actual derived coefficient map followed by pullback agrees with
pullback of the composite raw coefficient map. -/
@[reassoc]
theorem rightDerivedFunctorPullback_precomp
    (F' : C ⥤ E) [F'.Additive]
    (RF' : DerivedCategory C ⥤ DerivedCategory E)
    (ηF' : F'.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶
      DerivedCategory.Qh ⋙ RF')
    [RF'.IsRightDerivedFunctor ηF' (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))]
    (σ : F' ⟶ F) (τ : F ⟶ G ⋙ H) :
    rightDerivedNatTrans RF' RF ηF' ηF
        (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))
        (whiskerRight (σ.mapHomotopyCategory (ComplexShape.up ℤ)) DerivedCategory.Qh) ≫
      rightDerivedFunctorPullback F G H RH ηH RF ηF τ =
    rightDerivedFunctorPullback F' G H RH ηH RF' ηF' (σ ≫ τ) := by
  apply RF'.rightDerived_ext ηF'
    (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))
  rw [Functor.whiskerLeft_comp, ← Category.assoc, rightDerivedNatTrans_fac,
    Category.assoc, rightDerivedFunctorPullback_fac, rightDerivedFunctorPullback_fac]
  exact (rightDerivedFunctorPullbackUnit_precomp F G H RH ηH F' σ τ).symm

/-- Descent is functorial under actual postcomposition of the target unit. -/
@[reassoc]
theorem rightDerivedFunctorPullback_postcomp
    (RH' : DerivedCategory D ⥤ DerivedCategory E) (θ : RH ⟶ RH')
    (τ : F ⟶ G ⋙ H) :
    rightDerivedFunctorPullback F G H RH ηH RF ηF τ ≫
        whiskerLeft G.mapDerivedCategory θ =
      rightDerivedFunctorPullback F G H RH'
        (ηH ≫ whiskerLeft DerivedCategory.Qh θ) RF ηF τ := by
  apply RF.rightDerived_ext ηF (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))
  rw [Functor.whiskerLeft_comp, ← Category.assoc, rightDerivedFunctorPullback_fac,
    rightDerivedFunctorPullback_fac]
  exact (rightDerivedFunctorPullbackUnit_postcomp F G H RH ηH RH' θ τ).symm

/-- The identity target transformation acts by the identity postcomposition. -/
theorem rightDerivedFunctorPullback_postcomp_id (τ : F ⟶ G ⋙ H) :
    rightDerivedFunctorPullback F G H RH
        (ηH ≫ whiskerLeft DerivedCategory.Qh (𝟙 RH)) RF ηF τ =
      rightDerivedFunctorPullback F G H RH ηH RF ηF τ := by
  simp only [Functor.whiskerLeft_id', Category.comp_id]

/-- Composing target transformations before descent equals the two actual
postcompositions after descent. -/
theorem rightDerivedFunctorPullback_postcomp_comp
    (RH' RH'' : DerivedCategory D ⥤ DerivedCategory E)
    (θ : RH ⟶ RH') (κ : RH' ⟶ RH'') (τ : F ⟶ G ⋙ H) :
    rightDerivedFunctorPullback F G H RH ηH RF ηF τ ≫
        whiskerLeft G.mapDerivedCategory θ ≫ whiskerLeft G.mapDerivedCategory κ =
      rightDerivedFunctorPullback F G H RH''
        (ηH ≫ whiskerLeft DerivedCategory.Qh θ ≫
          whiskerLeft DerivedCategory.Qh κ) RF ηF τ := by
  rw [← Category.assoc, rightDerivedFunctorPullback_postcomp,
    rightDerivedFunctorPullback_postcomp, Category.assoc]

end CategoryTheory.Functor
