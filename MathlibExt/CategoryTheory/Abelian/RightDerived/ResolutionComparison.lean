/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


module

public import Mathlib.CategoryTheory.Abelian.RightDerived
public import MathlibExt.Algebra.Homology.Functor
public import MathlibExt.Algebra.Homology.HomologyMapSquare
public import MathlibExt.CategoryTheory.Abelian.Injective.ResolutionComparison
public import MathlibExt.CategoryTheory.Abelian.RightDerivedComparison

/-!
# Comparisons between right-derived cohomology calculations

Let `C`, `D` be abelian categories, with injective resolutions in `C`,
and let `F : C → D` be additive. Two injective resolutions of an object
compute canonically isomorphic cohomology through `R^nF`.
The comparisons commute with lifts of maps of resolved objects and
with natural transformations of additive functors. An additive
homology-preserving target functor also commutes with right derivation.
-/

/-
Attribution for the adapted naturality declarations:
> Copyright (c) 2026 @junekim623, Muse. All rights reserved.
> Released under Apache 2.0 license as described in the file LICENSE.
> Authors: @junekim623, Muse.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open CategoryTheory

universe v v' v'' u u' u''

namespace CategoryTheory.InjectiveResolution

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable [HasInjectiveResolutions C]

/-- Let `C`, `D` be abelian, with injective resolutions in `C`,
`F : C → D` additive and `I,J` injective resolutions of `X`.
The canonical comparison `Hⁿ(F(I)) ≅ Hⁿ(F(J))` is obtained by
passing through `R^nF(X)`. -/
noncomputable def cohomologyComparisonIso {X : C}
    (I J : InjectiveResolution X) (F : C ⥤ D) [F.Additive] (n : ℕ) :
    (HomologicalComplex.homologyFunctor D (ComplexShape.up ℕ) n).obj
        ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex) ≅
      (HomologicalComplex.homologyFunctor D (ComplexShape.up ℕ) n).obj
        ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj J.cocomplex) :=
  (I.isoRightDerivedObj F n).symm.trans (J.isoRightDerivedObj F n)

@[simp]
theorem cohomologyComparisonIso_refl {X : C} (I : InjectiveResolution X)
    (F : C ⥤ D) [F.Additive] (n : ℕ) :
    cohomologyComparisonIso I I F n = Iso.refl _ := by
  apply Iso.ext
  exact Iso.inv_hom_id _

theorem cohomologyComparisonIso_symm {X : C}
    (I J : InjectiveResolution X) (F : C ⥤ D) [F.Additive] (n : ℕ) :
    cohomologyComparisonIso J I F n =
      (cohomologyComparisonIso I J F n).symm :=
  rfl

@[simp]
theorem cohomologyComparisonIso_trans {X : C}
    (I J K : InjectiveResolution X) (F : C ⥤ D) [F.Additive] (n : ℕ) :
    (cohomologyComparisonIso I J F n).trans
        (cohomologyComparisonIso J K F n) =
      cohomologyComparisonIso I K F n := by
  apply Iso.ext
  simp only [cohomologyComparisonIso, Iso.trans_hom, Iso.symm_hom,
    Category.assoc, Iso.hom_inv_id_assoc]

/-- Let `C`, `D` be abelian, with injective resolutions in `C`,
and `F : C → D` additive. Given pairs `I_X,J_X` and `I_Y,J_Y`
of injective resolutions and lifts of the same map `f : X → Y`,
the degree-`n` cohomology maps commute with the canonical comparisons
between resolution choices. -/
theorem cohomologyComparisonIso_naturality
    {X Y : C} {IX JX : InjectiveResolution X}
    {IY JY : InjectiveResolution Y} {f : X ⟶ Y}
    (φI : InjectiveResolution.Hom IX IY f)
    (φJ : InjectiveResolution.Hom JX JY f)
    (F : C ⥤ D) [F.Additive] (n : ℕ) :
    (cohomologyComparisonIso IX JX F n).hom ≫
        (F.mapHomologicalComplex (ComplexShape.up ℕ) ⋙
          HomologicalComplex.homologyFunctor D (ComplexShape.up ℕ) n).map φJ.hom =
      (F.mapHomologicalComplex (ComplexShape.up ℕ) ⋙
          HomologicalComplex.homologyFunctor D (ComplexShape.up ℕ) n).map φI.hom ≫
        (cohomologyComparisonIso IY JY F n).hom := by
  have hJ : (F.rightDerived n).map f ≫ (JY.isoRightDerivedObj F n).hom =
      (JX.isoRightDerivedObj F n).hom ≫
        (F.mapHomologicalComplex (ComplexShape.up ℕ) ⋙
          HomologicalComplex.homologyFunctor D (ComplexShape.up ℕ) n).map φJ.hom := by
    rw [F.rightDerived_map_eq n f φJ.hom φJ.ι_comp_hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hI : (IX.isoRightDerivedObj F n).inv ≫ (F.rightDerived n).map f =
      (F.mapHomologicalComplex (ComplexShape.up ℕ) ⋙
          HomologicalComplex.homologyFunctor D (ComplexShape.up ℕ) n).map φI.hom ≫
        (IY.isoRightDerivedObj F n).inv := by
    rw [F.rightDerived_map_eq n f φI.hom φI.ι_comp_hom]
    simp only [Iso.inv_hom_id_assoc]
  change ((IX.isoRightDerivedObj F n).inv ≫ (JX.isoRightDerivedObj F n).hom) ≫
      (F.mapHomologicalComplex (ComplexShape.up ℕ) ⋙
        HomologicalComplex.homologyFunctor D (ComplexShape.up ℕ) n).map φJ.hom =
      (F.mapHomologicalComplex (ComplexShape.up ℕ) ⋙
        HomologicalComplex.homologyFunctor D (ComplexShape.up ℕ) n).map φI.hom ≫
        ((IY.isoRightDerivedObj F n).inv ≫ (JY.isoRightDerivedObj F n).hom)
  simp only [Category.assoc]
  rw [← hJ, ← Category.assoc, hI, Category.assoc]

/-- Let `C`, `D` be abelian, with injective resolutions in `C`,
`F,G : C → D` additive and `α : F → G`. For an injective resolution
`I` of `X`, the map `Hⁿ(F(I)) → Hⁿ(G(I))` commutes with the inverse
comparisons to `R^nF(X)` and `R^nG(X)`. -/
@[reassoc]
lemma isoRightDerivedObj_inv_naturality_functor
    {F G : C ⥤ D} [F.Additive] [G.Additive] {X : C}
    (I : InjectiveResolution X) (α : F ⟶ G) (n : ℕ) :
    HomologicalComplex.homologyMap
        ((NatTrans.mapHomologicalComplex α (ComplexShape.up ℕ)).app I.cocomplex) n ≫
        (I.isoRightDerivedObj G n).inv =
      (I.isoRightDerivedObj F n).inv ≫ (NatTrans.rightDerived α n).app X := by
  let τ : (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex ⟶
      (G.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex :=
    (NatTrans.mapHomologicalComplex α (ComplexShape.up ℕ)).app I.cocomplex
  have hr : (NatTrans.rightDerived α n).app X =
      (I.isoRightDerivedObj F n).hom ≫ HomologicalComplex.homologyMap τ n ≫
        (I.isoRightDerivedObj G n).inv := by
    simpa only [HomologicalComplex.homologyFunctor_map] using
      InjectiveResolution.rightDerived_app_eq α I n
  rw [hr]
  simp only [Iso.inv_hom_id_assoc]
  rfl

/-- Let `C`, `D` be abelian, with injective resolutions in `C`,
`F,G : C → D` additive and `α : F → G`. For an injective resolution
`I` of `X`, the forward comparisons from `R^nF(X)` and `R^nG(X)`
to resolution cohomology commute with `R^nα` and `Hⁿ(α_I)`. -/
@[reassoc]
lemma isoRightDerivedObj_hom_naturality_functor
    {F G : C ⥤ D} [F.Additive] [G.Additive] {X : C}
    (I : InjectiveResolution X) (α : F ⟶ G) (n : ℕ) :
    (NatTrans.rightDerived α n).app X ≫ (I.isoRightDerivedObj G n).hom =
      (I.isoRightDerivedObj F n).hom ≫ HomologicalComplex.homologyMap
        ((NatTrans.mapHomologicalComplex α (ComplexShape.up ℕ)).app I.cocomplex) n := by
  let τ : (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex ⟶
      (G.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex :=
    (NatTrans.mapHomologicalComplex α (ComplexShape.up ℕ)).app I.cocomplex
  have hr : (NatTrans.rightDerived α n).app X =
      (I.isoRightDerivedObj F n).hom ≫ HomologicalComplex.homologyMap τ n ≫
        (I.isoRightDerivedObj G n).inv := by
    simpa only [HomologicalComplex.homologyFunctor_map] using
      InjectiveResolution.rightDerived_app_eq α I n
  rw [hr]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rfl

end CategoryTheory.InjectiveResolution

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable {E : Type u''} [Category.{v''} E] [Abelian E]
variable [HasInjectiveResolutions C]

/-- A homology-preserving additive functor commutes with right-derived
functors under postcomposition. -/
noncomputable def rightDerivedCompIsoOfPreservesHomology
    (F : C ⥤ D) [F.Additive] (U : D ⥤ E) [U.Additive]
    [U.PreservesHomology] (n : ℕ) :
    F.rightDerived n ⋙ U ≅ (F ⋙ U).rightDerived n :=
  (F.rightDerivedCompIso U n).symm

private theorem chosenResolution_iso_refl (Y : C) :
    (injectiveResolution Y).iso = Iso.refl ((injectiveResolutions C).obj Y) := by
  apply Iso.ext
  change (HomotopyCategory.quotient C (ComplexShape.up ℕ)).map
      (InjectiveResolution.desc (𝟙 Y) (injectiveResolution Y) (injectiveResolution Y)) = 𝟙 _
  rw [← (HomotopyCategory.quotient C (ComplexShape.up ℕ)).map_id]
  exact HomotopyCategory.eq_of_homotopy _ _
    (InjectiveResolution.descIdHomotopy Y (injectiveResolution Y))

private theorem chosenResolution_isoRightDerivedToHomotopyCategoryObj
    (F : C ⥤ D) [F.Additive] (Y : C) :
    (injectiveResolution Y).isoRightDerivedToHomotopyCategoryObj F = Iso.refl _ := by
  unfold InjectiveResolution.isoRightDerivedToHomotopyCategoryObj
  let A := (injectiveResolutions C).obj Y
  let G := F.mapHomotopyCategory (ComplexShape.up ℕ)
  let φ : G.obj A ⟶ G.obj A :=
    (F.mapHomotopyCategoryFactors (ComplexShape.up ℕ)).hom.app
      (injectiveResolution Y).cocomplex
  apply Iso.ext
  change G.map (X := A) (Y := A) ((injectiveResolution Y).iso.hom : A ⟶ A) ≫ φ = 𝟙 _
  have hι : ((injectiveResolution Y).iso.hom : A ⟶ A) = 𝟙 A :=
    congrArg Iso.hom (chosenResolution_iso_refl Y)
  have hmap : G.map (X := A) (Y := A) ((injectiveResolution Y).iso.hom : A ⟶ A) =
      𝟙 (G.obj A) :=
    (congrArg (fun f : A ⟶ A => G.map (X := A) (Y := A) f) hι).trans (G.map_id A)
  exact (congrArg (fun f : G.obj A ⟶ G.obj A => f ≫ φ) hmap).trans
    ((Category.id_comp φ).trans
      (Functor.mapHomotopyCategoryFactors_hom_app F (injectiveResolution Y).cocomplex))

private theorem chosenResolution_isoRightDerivedObj
    (F : C ⥤ D) [F.Additive] (Y : C) (n : ℕ) :
    (injectiveResolution Y).isoRightDerivedObj F n =
      (HomotopyCategory.homologyFunctorFactors D (ComplexShape.up ℕ) n).app
        ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj
          (injectiveResolution Y).cocomplex) := by
  unfold InjectiveResolution.isoRightDerivedObj
  let A := F.rightDerivedToHomotopyCategory.obj Y
  let H := HomotopyCategory.homologyFunctor D (ComplexShape.up ℕ) n
  let K := (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj
    (injectiveResolution Y).cocomplex
  let φ : H.obj A ⟶ K.homology n :=
    (HomotopyCategory.homologyFunctorFactors D (ComplexShape.up ℕ) n).hom.app K
  apply Iso.ext
  change H.map (X := A) (Y := A)
      (((injectiveResolution Y).isoRightDerivedToHomotopyCategoryObj F).hom : A ⟶ A) ≫ φ = φ
  have hσ : (((injectiveResolution Y).isoRightDerivedToHomotopyCategoryObj F).hom : A ⟶ A) =
      𝟙 A :=
    congrArg Iso.hom (chosenResolution_isoRightDerivedToHomotopyCategoryObj F Y)
  have hmap : H.map (X := A) (Y := A)
      (((injectiveResolution Y).isoRightDerivedToHomotopyCategoryObj F).hom : A ⟶ A) =
        𝟙 (H.obj A) :=
    (congrArg (fun f : A ⟶ A => H.map (X := A) (Y := A) f) hσ).trans (H.map_id A)
  exact (congrArg (fun f : H.obj A ⟶ H.obj A => f ≫ φ) hmap).trans (Category.id_comp φ)

/-- Let `C`, `D` and `E` be abelian categories, with injective resolutions in `C`.
For additive `F : C ⥤ D` and additive homology-preserving `U : D ⥤ E`, in every degree
`n : ℕ` and at every `Y : C`, set `R := injectiveResolution Y`,
`K := (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj R.cocomplex`, and
`B := (HomologicalComplex.mapHomologyFunctorIso (c := ComplexShape.up ℕ) n U).app K`.
The forward native comparison, from `((F ⋙ U).rightDerived n).obj Y` to
`U.obj ((F.rightDerived n).obj Y)`, satisfies
```
(F.rightDerivedCompIso U n).hom.app Y =
  (R.isoRightDerivedObj (F ⋙ U) n).hom ≫ B.hom ≫ U.map (R.isoRightDerivedObj F n).inv
```
The ordered maps first compare the composite derived functor with homology on the
chosen resolution, then use the homology-preservation isomorphism for `U`, and finally
apply `U` to the inverse of the chosen-resolution comparison for `F`. -/
theorem rightDerivedCompIso_hom_app
    (F : C ⥤ D) [F.Additive] (U : D ⥤ E) [U.Additive]
    [U.PreservesHomology] (n : ℕ) (Y : C) :
    let R := injectiveResolution Y
    let K := (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj R.cocomplex
    let B := (HomologicalComplex.mapHomologyFunctorIso (c := ComplexShape.up ℕ) n U).app K
    (F.rightDerivedCompIso U n).hom.app Y =
      (R.isoRightDerivedObj (F ⋙ U) n).hom ≫ B.hom ≫
        U.map (R.isoRightDerivedObj F n).inv := by
  -- The resolution self-comparison is the identity in the homotopy category,
  -- using the homotopy of the identity descent.
  let R := injectiveResolution Y
  let K := (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj R.cocomplex
  let B := (HomologicalComplex.mapHomologyFunctorIso (c := ComplexShape.up ℕ) n U).app K
  let H := HomotopyCategory.homologyFunctor E (ComplexShape.up ℕ) n
  let χ := (Functor.mapHomologicalComplexCompIso (F := F) (G := U)
    (Iso.refl (F ⋙ U)) (ComplexShape.up ℕ)).app R.cocomplex
  have hχ : χ.inv = 𝟙 _ := by
    ext i
    rfl
  have hComp : ((F.mapHomotopyCategoryCompIso (Iso.refl (F ⋙ U))
      (ComplexShape.up ℕ)).app
        ((HomotopyCategory.quotient C (ComplexShape.up ℕ)).obj R.cocomplex)).inv = 𝟙 _ := by
    change (HomotopyCategory.quotient E (ComplexShape.up ℕ)).map χ.inv = 𝟙 _
    rw [hχ, Functor.map_id]
  have hU : (U.mapHomotopyCategoryHomologyIso (ComplexShape.up ℕ) n).hom.app
      ((HomotopyCategory.quotient D (ComplexShape.up ℕ)).obj K) =
      (HomotopyCategory.homologyFunctorFactors E (ComplexShape.up ℕ) n).hom.app
          ((U.mapHomologicalComplex (ComplexShape.up ℕ)).obj K) ≫ B.hom ≫
        U.map ((HomotopyCategory.homologyFunctorFactors D
          (ComplexShape.up ℕ) n).inv.app K) := by
    have hB : ((U.mapHomologicalComplexHomologyIso (ComplexShape.up ℕ) n).app K).hom =
        B.hom := rfl
    change (H.map ((U.mapHomotopyCategoryFactors (ComplexShape.up ℕ)).hom.app K) ≫
        (HomotopyCategory.homologyFunctorFactors E (ComplexShape.up ℕ) n).hom.app
          ((U.mapHomologicalComplex (ComplexShape.up ℕ)).obj K) ≫
        ((U.mapHomologicalComplexHomologyIso (ComplexShape.up ℕ) n).app K).hom ≫
        U.map ((HomotopyCategory.homologyFunctorFactors D
          (ComplexShape.up ℕ) n).inv.app K)) = _
    rw [Functor.mapHomotopyCategoryFactors_hom_app, Functor.map_id, Category.id_comp, hB]
  have hF := chosenResolution_isoRightDerivedObj F Y n
  have hFU := chosenResolution_isoRightDerivedObj (F ⋙ U) Y n
  change H.map (((F.mapHomotopyCategoryCompIso (Iso.refl (F ⋙ U))
      (ComplexShape.up ℕ)).app
        ((HomotopyCategory.quotient C (ComplexShape.up ℕ)).obj R.cocomplex)).inv) ≫
      (U.mapHomotopyCategoryHomologyIso (ComplexShape.up ℕ) n).hom.app
        ((HomotopyCategory.quotient D (ComplexShape.up ℕ)).obj K) = _
  rw [hComp, Functor.map_id, Category.id_comp]
  refine hU.trans ?_
  have h₁ : (HomotopyCategory.homologyFunctorFactors E (ComplexShape.up ℕ) n).hom.app
      ((U.mapHomologicalComplex (ComplexShape.up ℕ)).obj K) =
        (R.isoRightDerivedObj (F ⋙ U) n).hom :=
    (congrArg Iso.hom hFU).symm
  have h₂ : (HomotopyCategory.homologyFunctorFactors D (ComplexShape.up ℕ) n).inv.app K =
      (R.isoRightDerivedObj F n).inv :=
    (congrArg Iso.inv hF).symm
  exact congrArg₂ (fun f g => f ≫ B.hom ≫ U.map g) h₁ h₂

end CategoryTheory.Functor

end


/-
Authors of the representative calculation: @toskua and Avocado.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite

universe c d e vc vd ve
namespace CategoryTheory.Functor
variable {C : Type c} {D : Type d} {E : Type e}
  [Category.{vc} C] [Category.{vd} D] [Category.{ve} E]
  [Abelian C] [Abelian D] [Abelian E] [HasInjectiveResolutions C]

/-- Let `C`, `D`, `E` be abelian, with injective resolutions in `C`,
`F : C → D` and `P : C → E` additive, and `U : D → E` additive
and preserving homology. For `α : P → F ⋙ U` and the chosen resolution
`I` of `Y`, transporting `R^qα_Y` by the forward native postcomposition
comparison equals `H^q(α_I)` followed by the homology-preservation map
and the inverse comparison to `U(R^qF(Y))`. -/
theorem rightDerivedCompIso_hom_naturality_functor
    (F : C ⥤ D) [F.Additive] (U : D ⥤ E) [U.Additive] [U.PreservesHomology]
    (P : C ⥤ E) [P.Additive] (α : P ⟶ F ⋙ U) (Y : C) (q : ℕ) :
    let R := injectiveResolution Y
    let K := (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj R.cocomplex
    let B := (HomologicalComplex.mapHomologyFunctorIso (c := ComplexShape.up ℕ) q U).app K
    (R.isoRightDerivedObj P q).inv ≫ (NatTrans.rightDerived α q).app Y ≫
        (F.rightDerivedCompIso U q).hom.app Y =
      HomologicalComplex.homologyMap
          ((NatTrans.mapHomologicalComplex α (ComplexShape.up ℕ)).app R.cocomplex) q ≫
        B.hom ≫ U.map (R.isoRightDerivedObj F q).inv := by
  let R := injectiveResolution Y
  let K := (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj R.cocomplex
  let B := (HomologicalComplex.mapHomologyFunctorIso (c := ComplexShape.up ℕ) q U).app K
  let H := HomologicalComplex.homologyMap
    ((NatTrans.mapHomologicalComplex α (ComplexShape.up ℕ)).app R.cocomplex) q
  let J := R.isoRightDerivedObj (F ⋙ U) q
  let V := (F.rightDerivedCompIso U q).hom.app Y
  have hNat : H ≫ J.inv = (R.isoRightDerivedObj P q).inv ≫
      (NatTrans.rightDerived α q).app Y :=
    R.isoRightDerivedObj_inv_naturality_functor α q
  have hComp : V = J.hom ≫ B.hom ≫ U.map (R.isoRightDerivedObj F q).inv :=
    rightDerivedCompIso_hom_app F U q Y
  have hCancel : J.inv ≫ V = B.hom ≫ U.map (R.isoRightDerivedObj F q).inv :=
    (congrArg (fun k => J.inv ≫ k) hComp).trans
      (Iso.inv_hom_id_assoc J (B.hom ≫ U.map (R.isoRightDerivedObj F q).inv))
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun k => k ≫ V) hNat.symm).trans
      ((Category.assoc _ _ _).trans (congrArg (fun k => H ≫ k) hCancel)))

/-- The inverse right-derived postcomposition comparison commutes with a natural
transformation, using the canonical injective resolution of its argument. -/
theorem rightDerivedCompIsoOfPreservesHomology_inv_naturality_functor
    (F : C ⥤ D) [F.Additive] (U : D ⥤ E) [U.Additive] [U.PreservesHomology]
    (P : C ⥤ E) [P.Additive] (α : P ⟶ F ⋙ U) (Y : C) (q : ℕ) :
    let R := injectiveResolution Y
    let K := (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj R.cocomplex
    let B := (HomologicalComplex.mapHomologyFunctorIso (c := ComplexShape.up ℕ) q U).app K
    (R.isoRightDerivedObj P q).inv ≫ (NatTrans.rightDerived α q).app Y ≫
        ((F.rightDerivedCompIsoOfPreservesHomology U q).app Y).inv =
      HomologicalComplex.homologyMap
          ((NatTrans.mapHomologicalComplex α (ComplexShape.up ℕ)).app R.cocomplex) q ≫
        B.hom ≫ U.map (R.isoRightDerivedObj F q).inv :=
  rightDerivedCompIso_hom_naturality_functor F U P α Y q

end CategoryTheory.Functor

end
