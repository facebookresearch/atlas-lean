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

public import MathlibExt.CategoryTheory.Bicategory.EndConjugation.Monoidal
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.EndMonoidal
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Duality.StrongTrans.Basic
import MathlibExt.CategoryTheory.Bicategory.Adjunction.Operations
import MathlibExt.CategoryTheory.Bicategory.Interchange.Fast

/-!
# Endomorphism comparison from a pseudonatural transformation

For arbitrary bicategories and a strong transformation between pseudofunctors,
a component identified with the forward leg of a chosen adjoint equivalence
induces an isomorphism from end-conjugation of the first endomorphism functor
to the second. Its tensor equation uses pseudonaturality for composition and
the transported adjunction triangle, retaining the given unit and counit.
-/

@[expose] public section

namespace CategoryTheory.Pseudofunctor.StrongTrans

open Bicategory Pseudofunctor MonoidalCategory
open scoped Pseudofunctor.StrongTrans

/-- Contract the naturality square with the chosen counit after identifying
its transformation component with the forward leg of the adjoint equivalence. -/
def endComparisonComponent
    {B C : Type*} [Bicategory B] [Bicategory C]
    (P Q : B ⥤ᵖ C) (η : P ⟶ Q) (a : B)
    (e : P.obj a ≌ Q.obj a) (γ : η.app a ≅ e.hom)
    (X : a ⟶ a) :
    @Iso (Q.obj a ⟶ Q.obj a) (Bicategory.homCategory _ _)
      ((P.toPrelaxFunctor.mapFunctor a a ⋙
        Bicategory.EndConjugation.conjugationFunctor e).obj X)
      ((Q.toPrelaxFunctor.mapFunctor a a).obj X) :=
  Bicategory.whiskerLeftIso e.inv
      (Bicategory.whiskerLeftIso (P.map X) γ.symm) ≪≫
    Bicategory.whiskerLeftIso e.inv (η.naturality X) ≪≫
    Bicategory.whiskerLeftIso e.inv
      (Bicategory.whiskerRightIso γ (Q.map X)) ≪≫
    (Bicategory.associator e.inv e.hom (Q.map X)).symm ≪≫
    Bicategory.whiskerRightIso e.counit (Q.map X) ≪≫
    Bicategory.leftUnitor (Q.map X)

/-- The endomorphism mate respects the tensorators of the two pseudofunctor
endomorphism functors and the chosen conjugation functor. -/
theorem endComparisonComponent_tensor
    {B C : Type*} [Bicategory B] [Bicategory C]
    (P Q : B ⥤ᵖ C) (η : P ⟶ Q) (a : B)
    (e : P.obj a ≌ Q.obj a) (γ : η.app a ≅ e.hom)
    (X Y : a ⟶ a) :
    Functor.LaxMonoidal.μ
        (P.toPrelaxFunctor.mapFunctor a a ⋙
          Bicategory.EndConjugation.conjugationFunctor e) X Y ≫
      (endComparisonComponent P Q η a e γ (X ⊗ Y)).hom =
    ((endComparisonComponent P Q η a e γ X).hom ⊗ₘ
      (endComparisonComponent P Q η a e γ Y).hom) ≫
      Functor.LaxMonoidal.μ
        (Q.toPrelaxFunctor.mapFunctor a a) X Y := by
  -- Use the global end-map/conjugation/composite instances throughout, matching the
  -- statement elaboration; local copies would shadow them with opaque instances.
  -- Object projections `(P.mapFunctor a a).obj X = P.map X` hold by `rfl` and are used
  -- only through whole-term defeq (`rfl`/`change`), never through `rw` abstraction.
  have hPM0 : Functor.LaxMonoidal.μ (P.toPrelaxFunctor.mapFunctor a a) X Y =
    ((Pseudofunctor.endMapCoreMonoidal P a).μIso X Y).hom := rfl
  have hCM0 : Functor.LaxMonoidal.μ (EndConjugation.conjugationFunctor e)
      ((P.toPrelaxFunctor.mapFunctor a a).obj X)
      ((P.toPrelaxFunctor.mapFunctor a a).obj Y) =
    (((EndConjugation.conjugationCoreMonoidal e).μIso
      ((P.toPrelaxFunctor.mapFunctor a a).obj X)
      ((P.toPrelaxFunctor.mapFunctor a a).obj Y))).hom := rfl
  have hScomp : Functor.LaxMonoidal.μ
      (P.toPrelaxFunctor.mapFunctor a a ⋙ EndConjugation.conjugationFunctor e) X Y =
    Functor.LaxMonoidal.μ (EndConjugation.conjugationFunctor e)
      ((P.toPrelaxFunctor.mapFunctor a a).obj X)
      ((P.toPrelaxFunctor.mapFunctor a a).obj Y) ≫
      (EndConjugation.conjugationFunctor e).map
        (Functor.LaxMonoidal.μ (P.toPrelaxFunctor.mapFunctor a a) X Y) := rfl
  have hScompTyped :
      Functor.LaxMonoidal.μ
        (P.toPrelaxFunctor.mapFunctor a a ⋙
          EndConjugation.conjugationFunctor e) X Y =
      ((EndConjugation.conjugationCoreMonoidal e).μIso
        ((P.toPrelaxFunctor.mapFunctor a a).obj X)
        ((P.toPrelaxFunctor.mapFunctor a a).obj Y)).hom ≫
      (EndConjugation.conjugationFunctor e).map
        ((Pseudofunctor.endMapCoreMonoidal P a).μIso X Y).hom := by
    rw [hScomp, hCM0, hPM0]
  have hQM0 : Functor.LaxMonoidal.μ (Q.toPrelaxFunctor.mapFunctor a a) X Y =
    ((Pseudofunctor.endMapCoreMonoidal Q a).μIso X Y).hom := rfl
  have hAPI := Pseudofunctor.StrongTrans.naturality_comp_coop_lb
    (F := P) (G := Q) η X Y
  -- Transported triangle for the changed forward leg `η.app a`.
  let adjη : η.app a ⊣ e.inv := e.toAdjunction.ofIsoLeft γ.symm
  have htri : Bicategory.leftZigzag adjη.unit adjη.counit =
      (Bicategory.leftUnitor (η.app a)).hom ≫
        (Bicategory.rightUnitor (η.app a)).inv :=
    adjη.left_triangle
  -- Peel both boundary isomorphisms before unfolding the conjugation tensorator.
  rw [hScompTyped, hQM0]
  rw [← cancel_epi
    ((EndConjugation.conjugationCoreMonoidal e).μIso
      ((P.toPrelaxFunctor.mapFunctor a a).obj X)
      ((P.toPrelaxFunctor.mapFunctor a a).obj Y)).inv]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← cancel_mono
    ((Pseudofunctor.endMapCoreMonoidal Q a).μIso X Y).inv]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  -- Inverse-μ projection: factors reverse the hom formula; the middle term
  -- exposes `e.unit.hom` for the transported triangle.
  let muIso : @Iso (Q.obj a ⟶ Q.obj a) (Bicategory.homCategory _ _)
      ((e.inv ≫ (P.map X ≫ e.hom)) ≫
        (e.inv ≫ (P.map Y ≫ e.hom)))
      (e.inv ≫ ((P.map X ≫ P.map Y) ≫ e.hom)) :=
    EndConjugation.conjugationMuIso e (P.map X) (P.map Y)
  let muInv := muIso.inv
  let rawSix : @Quiver.Hom (Q.obj a ⟶ Q.obj a)
      (Bicategory.homCategory _ _).toQuiver
      (e.inv ≫ ((P.map X ≫ P.map Y) ≫ e.hom))
      ((e.inv ≫ (P.map X ≫ e.hom)) ≫ (e.inv ≫ (P.map Y ≫ e.hom))) :=
    Bicategory.whiskerLeft e.inv
        (Bicategory.associator (P.map X) (P.map Y) e.hom).hom ≫
      Bicategory.whiskerLeft e.inv
        (Bicategory.whiskerLeft (P.map X)
          (Bicategory.leftUnitor (P.map Y ≫ e.hom)).inv) ≫
      Bicategory.whiskerLeft e.inv
        (Bicategory.whiskerLeft (P.map X)
          (Bicategory.whiskerRight e.unit.hom (P.map Y ≫ e.hom))) ≫
      Bicategory.whiskerLeft e.inv
        (Bicategory.whiskerLeft (P.map X)
          (Bicategory.associator e.hom e.inv (P.map Y ≫ e.hom)).hom) ≫
      Bicategory.whiskerLeft e.inv
        (Bicategory.associator (P.map X) e.hom
          (e.inv ≫ P.map Y ≫ e.hom)).inv ≫
      (Bicategory.associator e.inv (P.map X ≫ e.hom)
        (e.inv ≫ P.map Y ≫ e.hom)).inv
  have hMuInv : muInv = rawSix := by
    dsimp only [muInv, muIso, rawSix,
      EndConjugation.conjugationMuIso, Iso.trans, Iso.symm,
      Bicategory.whiskerLeftIso, Bicategory.whiskerRightIso]
    simp only [Category.assoc]
    exact Category.assoc
      (Bicategory.whiskerLeft e.inv
        (Bicategory.associator (P.map X) (P.map Y) e.hom).hom)
      (Bicategory.whiskerLeft e.inv
        (Bicategory.whiskerLeft (P.map X)
          (Bicategory.leftUnitor (P.map Y ≫ e.hom)).inv)) _
  have hXYfold : (endComparisonComponent P Q η a e γ (X ≫ Y)).hom =
      Bicategory.whiskerLeft e.inv
        (Bicategory.whiskerLeft (P.map (X ≫ Y)) γ.symm.hom) ≫
      Bicategory.whiskerLeft e.inv (η.naturality (X ≫ Y)).hom ≫
      Bicategory.whiskerLeft e.inv
        (Bicategory.whiskerRight γ.hom (Q.map (X ≫ Y))) ≫
      (Bicategory.associator e.inv e.hom (Q.map (X ≫ Y))).inv ≫
      Bicategory.whiskerRight e.counit.hom (Q.map (X ≫ Y)) ≫
      (Bicategory.leftUnitor (Q.map (X ≫ Y))).hom := rfl
  -- Shared midpoint: fully bridged composite with all three reassociations.
  let common : @Quiver.Hom (Q.obj a ⟶ Q.obj a)
      (Bicategory.homCategory _ _).toQuiver
      (e.inv ≫ ((P.map X ≫ P.map Y) ≫ e.hom))
      (Q.map X ≫ Q.map Y) :=
    (Bicategory.associator e.inv (P.map X ≫ P.map Y) e.hom).inv ≫
    (Bicategory.whiskerLeft (e.inv ≫ P.map X ≫ P.map Y) γ.symm.hom) ≫
    (Bicategory.whiskerRight
      (Bicategory.associator e.inv (P.map X) (P.map Y)).inv
      (η.app a)) ≫
    (Bicategory.associator (e.inv ≫ P.map X) (P.map Y) (η.app a)).hom ≫
    (Bicategory.whiskerLeft (e.inv ≫ P.map X) (η.naturality Y).hom) ≫
    (Bicategory.associator (e.inv ≫ P.map X) (η.app a) (Q.map Y)).inv ≫
    (Bicategory.whiskerRight
      (Bicategory.associator e.inv (P.map X) (η.app a)).hom
      (Q.map Y)) ≫
    (Bicategory.whiskerRight (Bicategory.whiskerLeft e.inv (η.naturality X).hom) (Q.map Y)) ≫
    (Bicategory.whiskerRight
      (Bicategory.associator e.inv (η.app a) (Q.map X)).inv
      (Q.map Y)) ≫
    (Bicategory.associator (e.inv ≫ η.app a) (Q.map X) (Q.map Y)).hom ≫
    (Bicategory.whiskerRight (Bicategory.whiskerLeft e.inv γ.hom) (Q.map X ≫ Q.map Y)) ≫
    (Bicategory.whiskerRight e.counit.hom (Q.map X ≫ Q.map Y)) ≫
    (Bicategory.leftUnitor (Q.map X ≫ Q.map Y)).hom
  let withTriangle : @Quiver.Hom (Q.obj a ⟶ Q.obj a)
      (Bicategory.homCategory _ _).toQuiver
      (e.inv ≫ ((P.map X ≫ P.map Y) ≫ e.hom))
      (Q.map X ≫ Q.map Y) :=
    (Bicategory.associator e.inv (P.map X ≫ P.map Y) e.hom).inv ≫
    (Bicategory.whiskerLeft (e.inv ≫ P.map X ≫ P.map Y) γ.symm.hom) ≫
    (Bicategory.whiskerRight
      (Bicategory.associator e.inv (P.map X) (P.map Y)).inv
      (η.app a)) ≫
    (Bicategory.associator (e.inv ≫ P.map X) (P.map Y) (η.app a)).hom ≫
    (Bicategory.whiskerLeft (e.inv ≫ P.map X) (η.naturality Y).hom) ≫
    (Bicategory.whiskerLeft (e.inv ≫ P.map X)
      (Bicategory.whiskerRight (Bicategory.leftUnitor (η.app a)).inv (Q.map Y))) ≫
    (Bicategory.whiskerLeft (e.inv ≫ P.map X)
      (Bicategory.whiskerRight (Bicategory.leftZigzag adjη.unit adjη.counit) (Q.map Y))) ≫
    (Bicategory.whiskerLeft (e.inv ≫ P.map X)
      (Bicategory.whiskerRight (Bicategory.rightUnitor (η.app a)).hom (Q.map Y))) ≫
    (Bicategory.associator (e.inv ≫ P.map X) (η.app a) (Q.map Y)).inv ≫
    (Bicategory.whiskerRight
      (Bicategory.associator e.inv (P.map X) (η.app a)).hom
      (Q.map Y)) ≫
    (Bicategory.whiskerRight (Bicategory.whiskerLeft e.inv (η.naturality X).hom) (Q.map Y)) ≫
    (Bicategory.whiskerRight
      (Bicategory.associator e.inv (η.app a) (Q.map X)).inv
      (Q.map Y)) ≫
    (Bicategory.associator (e.inv ≫ η.app a) (Q.map X) (Q.map Y)).hom ≫
    (Bicategory.whiskerRight (Bicategory.whiskerLeft e.inv γ.hom) (Q.map X ≫ Q.map Y)) ≫
    (Bicategory.whiskerRight e.counit.hom (Q.map X ≫ Q.map Y)) ≫
    (Bicategory.leftUnitor (Q.map X ≫ Q.map Y)).hom
  have hPeelLeft :
      (EndConjugation.conjugationFunctor e).map
        ((Pseudofunctor.endMapCoreMonoidal P a).μIso X Y).hom ≫
      (endComparisonComponent P Q η a e γ (X ⊗ Y)).hom ≫
      ((Pseudofunctor.endMapCoreMonoidal Q a).μIso X Y).inv =
      ((Bicategory.whiskerLeft e.inv
        (Bicategory.whiskerRight (P.mapComp X Y).inv e.hom) ≫
      (endComparisonComponent P Q η a e γ (X ≫ Y)).hom ≫
      (Q.mapComp X Y).hom :
        @Quiver.Hom (Q.obj a ⟶ Q.obj a)
          (Bicategory.homCategory _ _).toQuiver
          (e.inv ≫ ((P.map X ≫ P.map Y) ≫ e.hom))
          (Q.map X ≫ Q.map Y))) := by
    rfl
  have hPeelRight :
      (((EndConjugation.conjugationCoreMonoidal e).μIso
        ((P.toPrelaxFunctor.mapFunctor a a).obj X)
        ((P.toPrelaxFunctor.mapFunctor a a).obj Y)).inv) ≫
      ((endComparisonComponent P Q η a e γ X).hom ⊗ₘ
        (endComparisonComponent P Q η a e γ Y).hom) =
      ((muInv ≫
        ((Bicategory.whiskerLeft
          ((EndConjugation.conjugationFunctor e).obj (P.map X))
          (endComparisonComponent P Q η a e γ Y).hom) ≫
        (Bicategory.whiskerRight
          (endComparisonComponent P Q η a e γ X).hom (Q.map Y))) :
        @Quiver.Hom (Q.obj a ⟶ Q.obj a)
          (Bicategory.homCategory _ _).toQuiver
          (e.inv ≫ ((P.map X ≫ P.map Y) ≫ e.hom))
          (Q.map X ≫ Q.map Y))) := by
    rw [MonoidalCategory.tensorHom_def']
    rfl
  have hLeft :
      ((Bicategory.whiskerLeft e.inv
        (Bicategory.whiskerRight (P.mapComp X Y).inv e.hom) ≫
      (endComparisonComponent P Q η a e γ (X ≫ Y)).hom ≫
      (Q.mapComp X Y).hom :
        @Quiver.Hom (Q.obj a ⟶ Q.obj a)
          (Bicategory.homCategory _ _).toQuiver
          (e.inv ≫ ((P.map X ≫ P.map Y) ≫ e.hom))
          (Q.map X ≫ Q.map Y))) = common := by
    rw [hXYfold]
    calc _ = (Bicategory.associator e.inv (P.map X ≫ P.map Y) e.hom).inv ≫
          ((Bicategory.whiskerLeft (e.inv ≫ P.map X ≫ P.map Y) γ.symm.hom) ≫
          ((Bicategory.associator e.inv (P.map X ≫ P.map Y) (η.app a)).hom ≫
          ((Bicategory.whiskerLeft e.inv
            (Bicategory.whiskerRight (P.mapComp X Y).inv (η.app a) ≫
            (η.naturality (X ≫ Y)).hom)) ≫
          ((Bicategory.whiskerLeft e.inv
            (Bicategory.whiskerLeft (η.app a) (Q.mapComp X Y).hom)) ≫
          ((Bicategory.whiskerLeft e.inv
            (Bicategory.whiskerRight γ.hom (Q.map X ≫ Q.map Y))) ≫
          ((Bicategory.associator e.inv e.hom (Q.map X ≫ Q.map Y)).inv ≫
          ((Bicategory.whiskerRight e.counit.hom (Q.map X ≫ Q.map Y)) ≫
          (Bicategory.leftUnitor (Q.map X ≫ Q.map Y)).hom))))))) := by
          dsimp
          interchange'
      _ = common := by
          rw [hAPI]
          rw [← Category.assoc _ (Bicategory.whiskerLeft e.inv
            (Bicategory.whiskerLeft (η.app a) (Q.mapComp X Y).hom)) _]
          rw [← Bicategory.whiskerLeft_comp]
          rw [Category.assoc _ (Bicategory.whiskerLeft (η.app a)
            (Q.mapComp X Y).inv) _]
          rw [← Bicategory.whiskerLeft_comp]
          rw [Iso.inv_hom_id]
          simp only [Bicategory.whiskerLeft_id, Category.comp_id, Category.assoc]
          dsimp only [common]
          dsimp
          interchange'
  -- Shadow the reducible `EndMonoidal` diamond so every nested `≫` in the
  -- manual pasting below elaborates with `homCategory` (the `letI` affects
  -- elaboration, hence the scoped style-linter exemption).
  set_option linter.style.haveILetI false in
  have hRight :
      ((muInv ≫
        ((Bicategory.whiskerLeft
          ((EndConjugation.conjugationFunctor e).obj (P.map X))
          (endComparisonComponent P Q η a e γ Y).hom) ≫
        (Bicategory.whiskerRight
          (endComparisonComponent P Q η a e γ X).hom (Q.map Y))) :
        @Quiver.Hom (Q.obj a ⟶ Q.obj a)
          (Bicategory.homCategory _ _).toQuiver
          (e.inv ≫ ((P.map X ≫ P.map Y) ≫ e.hom))
          (Q.map X ≫ Q.map Y))) = withTriangle := by
    letI : Category (Q.obj a ⟶ Q.obj a) := Bicategory.homCategory _ _
    rw [hMuInv]
    change ((rawSix ≫
        ((Bicategory.whiskerLeft
          (e.inv ≫ P.map X ≫ e.hom)
          (Bicategory.whiskerLeft e.inv
            (Bicategory.whiskerLeft (P.map Y) γ.symm.hom) ≫
          Bicategory.whiskerLeft e.inv (η.naturality Y).hom ≫
          Bicategory.whiskerLeft e.inv
            (Bicategory.whiskerRight γ.hom (Q.map Y)) ≫
          (Bicategory.associator e.inv e.hom (Q.map Y)).inv ≫
          Bicategory.whiskerRight e.counit.hom (Q.map Y) ≫
          (Bicategory.leftUnitor (Q.map Y)).hom)) ≫
        (Bicategory.whiskerRight
          (Bicategory.whiskerLeft e.inv
            (Bicategory.whiskerLeft (P.map X) γ.symm.hom) ≫
          Bicategory.whiskerLeft e.inv (η.naturality X).hom ≫
          Bicategory.whiskerLeft e.inv
            (Bicategory.whiskerRight γ.hom (Q.map X)) ≫
          (Bicategory.associator e.inv e.hom (Q.map X)).inv ≫
          Bicategory.whiskerRight e.counit.hom (Q.map X) ≫
          (Bicategory.leftUnitor (Q.map X)).hom) (Q.map Y))) :
        @Quiver.Hom (Q.obj a ⟶ Q.obj a)
          (Bicategory.homCategory _ _).toQuiver
          (e.inv ≫ ((P.map X ≫ P.map Y) ≫ e.hom))
          (Q.map X ≫ Q.map Y)) = withTriangle)
    dsimp only [withTriangle, rawSix]
    simp only [Bicategory.leftZigzag, adjη,
      Adjunction.ofIsoLeft_unit, Adjunction.ofIsoLeft_counit,
      Iso.symm_hom, Iso.symm_inv]
    simp only [Bicategory.whiskerLeft_comp, Bicategory.comp_whiskerRight]
    have hSwapY6X1 : ((Bicategory.whiskerLeft
          (e.inv ≫ P.map X ≫ e.hom)
          (Bicategory.leftUnitor (Q.map Y)).hom ≫
        Bicategory.whiskerRight
          (Bicategory.whiskerLeft e.inv
            (Bicategory.whiskerLeft (P.map X) γ.inv)) (Q.map Y) :
        @Quiver.Hom (Q.obj a ⟶ Q.obj a)
          (Bicategory.homCategory _ _).toQuiver _ _) =
        (Bicategory.whiskerRight
          (Bicategory.whiskerLeft e.inv
            (Bicategory.whiskerLeft (P.map X) γ.inv))
          ((𝟙 (Q.obj a) : Q.obj a ⟶ Q.obj a) ≫ Q.map Y) ≫
        Bicategory.whiskerLeft (e.inv ≫ (P.map X ≫ η.app a))
          (Bicategory.leftUnitor (Q.map Y)).hom :
        @Quiver.Hom (Q.obj a ⟶ Q.obj a)
          (Bicategory.homCategory _ _).toQuiver _ _)) := by
      exact Bicategory.whisker_exchange _ _
    -- Swap the 12th/13th factors (`Y6` past `X1`) via a tactic slice, which
    -- isolates the pair up to association.
    slice_lhs 12 13 => rw [hSwapY6X1]
    interchange'
  have hTriangle : withTriangle = common := by
    dsimp only [withTriangle, common]
    rw [htri]
    simp only [Iso.symm_hom]
    bicategory
  exact hPeelLeft.trans (hLeft.trans (hTriangle.symm.trans
    (hRight.symm.trans hPeelRight.symm)))

end CategoryTheory.Pseudofunctor.StrongTrans
