/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.AugmentedResolutionComplexPrecomposition
public import MathlibExt.CategoryTheory.Abelian.RightDerived.AugmentedResolutionNaturality
public import Mathlib.Algebra.Category.Grp.Abelian

/-!
# Naturality of computed augmented comparison values

An augmentation-compatible complex map and a coefficient natural transformation
carry a cohomology class to the same derived value as their canonical derived maps.
This holds in every degree. After an augmentation-compatible source identification,
the initial derived value may be computed by either original comparison route.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
universe u₁ u₂ u₃ v₁ v₂
open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Functor

/-- For arbitrary degree and additive-group-valued coefficients, mapping a class
by a coefficient transformation and an augmentation-compatible complex map commutes
with the augmented comparison and the two corresponding right-derived maps. -/
theorem augmentedResolutionComputedValue_naturality
    {C : Type u₁} [Category.{v₁} C] [Abelian C] [HasInjectiveResolutions C]
    {F G : C ⥤ AddCommGrpCat.{u₂}} [F.Additive] [G.Additive]
    (τ : F ⟶ G) {X Y : C} {I K : CochainComplex C ℕ}
    (ι : (CochainComplex.single₀ C).obj X ⟶ I)
    (κ : (CochainComplex.single₀ C).obj Y ⟶ K) [QuasiIso ι] [QuasiIso κ]
    (f : X ⟶ Y) (a : I ⟶ K)
    (ha : ι ≫ a = (CochainComplex.single₀ C).map f ≫ κ)
    (n : ℕ) (z : ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I).homology n) :
    (G.augmentedResolutionToRightDerivedHom K κ n)
      (HomologicalComplex.homologyMap
        ((G.mapHomologicalComplex (ComplexShape.up ℕ)).map a) n
        (HomologicalComplex.homologyMap
          ((NatTrans.mapHomologicalComplex τ (ComplexShape.up ℕ)).app I) n z)) =
    (G.rightDerived n).map f
      ((NatTrans.rightDerived τ n).app X
        ((F.augmentedResolutionToRightDerivedHom I ι n) z)) := by
  have h :
      HomologicalComplex.homologyMap
          ((NatTrans.mapHomologicalComplex τ (ComplexShape.up ℕ)).app I) n ≫
        HomologicalComplex.homologyMap
          ((G.mapHomologicalComplex (ComplexShape.up ℕ)).map a) n ≫
        G.augmentedResolutionToRightDerivedHom K κ n =
      F.augmentedResolutionToRightDerivedHom I ι n ≫
        (NatTrans.rightDerived τ n).app X ≫ (G.rightDerived n).map f := by
    have hs := G.augmentedResolutionToRightDerivedHom_naturality ι κ f a ha n
    have ht := augmentedResolutionToRightDerivedHom_naturality_functor τ I ι n
    calc
      _ = HomologicalComplex.homologyMap
            ((NatTrans.mapHomologicalComplex τ (ComplexShape.up ℕ)).app I) n ≫
          G.augmentedResolutionToRightDerivedHom I ι n ≫ (G.rightDerived n).map f :=
        congrArg (fun m => HomologicalComplex.homologyMap
          ((NatTrans.mapHomologicalComplex τ (ComplexShape.up ℕ)).app I) n ≫ m) hs
      _ = (HomologicalComplex.homologyMap
            ((NatTrans.mapHomologicalComplex τ (ComplexShape.up ℕ)).app I) n ≫
          G.augmentedResolutionToRightDerivedHom I ι n) ≫ (G.rightDerived n).map f :=
        (Category.assoc _ _ _).symm
      _ = (F.augmentedResolutionToRightDerivedHom I ι n ≫
          (NatTrans.rightDerived τ n).app X) ≫ (G.rightDerived n).map f :=
        congrArg (fun m => m ≫ (G.rightDerived n).map f) ht
      _ = _ := Category.assoc _ _ _
  exact congrArg (fun m :
    ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I).homology n ⟶
      (G.rightDerived n).obj Y => m z) h

/-- After an actual augmentation-compatible source and complex identification,
the transported class remains natural under an augmentation-compatible map over
`J(f)` and a coefficient transformation. Its initial derived value is computed
along the original route that compares first and then changes the source. -/
theorem augmentedComparisonComputedValue_source_naturality
    {C : Type u₁} [Category.{v₁} C] [Abelian C] [HasInjectiveResolutions C]
    {D : Type u₂} [Category.{v₂} D] [Abelian D] [HasInjectiveResolutions D]
    (J : C ⥤ D) [J.Additive] [J.PreservesInjectiveObjects] [J.PreservesHomology]
    {B B' : D ⥤ AddCommGrpCat.{u₃}} [B.Additive] [B'.Additive]
    {P : C ⥤ AddCommGrpCat.{u₃}} [P.Additive]
    (α : P ≅ J ⋙ B) (τ : B ⟶ B') {X Y : C} (f : X ⟶ Y)
    (I : CochainComplex C ℕ) (ι : (CochainComplex.single₀ C).obj X ⟶ I) [QuasiIso ι]
    (K : CochainComplex D ℕ) (κ : (CochainComplex.single₀ D).obj (J.obj X) ⟶ K)
    [QuasiIso κ]
    (e : (J.mapHomologicalComplex (ComplexShape.up ℕ)).obj I ≅ K)
    (haug : ((HomologicalComplex.singleMapHomologicalComplex J (ComplexShape.up ℕ) 0).inv.app X ≫
      (J.mapHomologicalComplex (ComplexShape.up ℕ)).map ι) ≫ e.hom = κ)
    (K' : CochainComplex D ℕ)
    (κ' : (CochainComplex.single₀ D).obj (J.obj Y) ⟶ K') [QuasiIso κ']
    (b : K ⟶ K') (hb : κ ≫ b = (CochainComplex.single₀ D).map (J.map f) ≫ κ')
    (n : ℕ) (z : ((P.mapHomologicalComplex (ComplexShape.up ℕ)).obj I).homology n) :
    (B'.augmentedResolutionToRightDerivedHom K' κ' n)
      (HomologicalComplex.homologyMap
        ((B'.mapHomologicalComplex (ComplexShape.up ℕ)).map b) n
        (HomologicalComplex.homologyMap
          ((NatTrans.mapHomologicalComplex τ (ComplexShape.up ℕ)).app K) n
          (HomologicalComplex.homologyMap
            (((Functor.mapHomologicalComplexCompIso α.symm (ComplexShape.up ℕ)).app I).symm ≪≫
              (B.mapHomologicalComplex (ComplexShape.up ℕ)).mapIso e).hom n z))) =
    (B'.rightDerived n).map (J.map f)
      ((NatTrans.rightDerived τ n).app (J.obj X)
        ((P.augmentedResolutionToRightDerivedHom I ι n ≫
          (rightDerivedPrecompIsoOfIso J B α n).hom.app X) z)) := by
  let y : ((B.mapHomologicalComplex (ComplexShape.up ℕ)).obj K).homology n :=
    HomologicalComplex.homologyMap
      (((Functor.mapHomologicalComplexCompIso α.symm (ComplexShape.up ℕ)).app I).symm ≪≫
        (B.mapHomologicalComplex (ComplexShape.up ℕ)).mapIso e).hom n z
  have hroute : (B.augmentedResolutionToRightDerivedHom K κ n) y =
      (P.augmentedResolutionToRightDerivedHom I ι n ≫
        (rightDerivedPrecompIsoOfIso J B α n).hom.app X) z := by
    have hmaps := augmentedComplexPrecomposition_of_augmentation J B α I ι K κ e haug n
    exact ConcreteCategory.congr_hom hmaps z
  have hvalue := augmentedResolutionComputedValue_naturality τ κ κ' (J.map f) b hb n y
  rw [hroute] at hvalue
  exact hvalue

end CategoryTheory.Functor
