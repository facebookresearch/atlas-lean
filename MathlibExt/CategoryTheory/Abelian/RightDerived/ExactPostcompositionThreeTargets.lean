/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.ExactPostcompositionCoherence
public import MathlibExt.CategoryTheory.Abelian.RightDerived.CompositionNaturality

/-!
# Three exact target changes in ordinary right derivation

Three exact additive target functors transport a right-derived object through
the three existing comparison maps. Their composite agrees with the direct
comparison. The inverse maps occur in reverse order, and the same comparison
preserves the original degree-zero unit and connecting map.

Source coefficient maps and transformations of the final exact target are
arbitrary natural transformations. Their squares use the same three comparison
maps. All five category universes and hom universes are independent.
-/

@[expose] public noncomputable section

open CategoryTheory.Limits

universe uC vC uD vD uE vE uA vA uB vB

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasInjectiveResolutions C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  {A : Type uA} [Category.{vA} A] [Abelian A]
  {B : Type uB} [Category.{vB} B] [Abelian B]
  (F : C ⥤ D) [F.Additive]
  (G : D ⥤ E) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  (H : E ⥤ A) [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]
  (J : A ⥤ B) [J.Additive] [PreservesFiniteLimits J] [PreservesFiniteColimits J]

/-- The direct comparison is the three original target comparisons in their order. -/
@[reassoc]
theorem rightDerivedCompIso_three_targets_hom_app (n : ℕ) (X : C) :
    (F.rightDerivedCompIso ((G ⋙ H) ⋙ J) n).hom.app X =
      (((F ⋙ G) ⋙ H).rightDerivedCompIso J n).hom.app X ≫
        J.map (((F ⋙ G).rightDerivedCompIso H n).hom.app X) ≫
        J.map (H.map ((F.rightDerivedCompIso G n).hom.app X)) := by
  rw [rightDerivedCompIso_comp_hom_app F (G ⋙ H) J n X,
    rightDerivedCompIso_comp_hom_app F G H n X, J.map_comp, Category.assoc]

/-- Three inverse target changes give the inverse direct comparison. -/
@[reassoc]
theorem rightDerivedCompIso_three_targets_inv_app (n : ℕ) (X : C) :
    (F.rightDerivedCompIso ((G ⋙ H) ⋙ J) n).inv.app X =
      J.map (H.map ((F.rightDerivedCompIso G n).inv.app X)) ≫
        J.map (((F ⋙ G).rightDerivedCompIso H n).inv.app X) ≫
        (((F ⋙ G) ⋙ H).rightDerivedCompIso J n).inv.app X := by
  let eG := (F.rightDerivedCompIso G n).app X
  let eH := ((F ⋙ G).rightDerivedCompIso H n).app X
  let eJ := (((F ⋙ G) ⋙ H).rightDerivedCompIso J n).app X
  let e := (F.rightDerivedCompIso ((G ⋙ H) ⋙ J) n).app X
  have he : e = eJ ≪≫ J.mapIso eH ≪≫ J.mapIso (H.mapIso eG) := by
    apply Iso.ext
    simpa only [e, eG, eH, eJ, Iso.trans_hom, Functor.mapIso_hom,
      Iso.app_hom, Category.assoc] using
      rightDerivedCompIso_three_targets_hom_app F G H J n X
  simpa only [e, eG, eH, eJ, Iso.trans_inv, Functor.mapIso_inv,
    Iso.app_inv, Category.assoc] using congrArg Iso.inv he

/-- The three comparisons carry the original unit to its three mapped images. -/
@[reassoc]
theorem toRightDerivedZero_comp_three_targets_hom_app (X : C) :
    (((F ⋙ G) ⋙ H) ⋙ J).toRightDerivedZero.app X ≫
        (((F ⋙ G) ⋙ H).rightDerivedCompIso J 0).hom.app X ≫
        J.map (((F ⋙ G).rightDerivedCompIso H 0).hom.app X) ≫
        J.map (H.map ((F.rightDerivedCompIso G 0).hom.app X)) =
      J.map (H.map (G.map (F.toRightDerivedZero.app X))) := by
  rw [← rightDerivedCompIso_three_targets_hom_app F G H J 0 X]
  exact toRightDerivedZero_comp_rightDerivedCompIso_hom_app F ((G ⋙ H) ⋙ J) X

/-- The same three comparisons transport the original connecting map in every degree. -/
@[reassoc]
theorem rightDerivedCompIso_three_targets_connecting_app (n : ℕ)
    (S : ShortComplex.ShortExactSequences C) :
    ((((F ⋙ G) ⋙ H).rightDerivedCompIso J n).hom.app S.obj.X₃ ≫
        J.map (((F ⋙ G).rightDerivedCompIso H n).hom.app S.obj.X₃) ≫
        J.map (H.map ((F.rightDerivedCompIso G n).hom.app S.obj.X₃))) ≫
        J.map (H.map (G.map ((Functor.rightDerivedConnecting F n).app S))) =
      (Functor.rightDerivedConnecting (((F ⋙ G) ⋙ H) ⋙ J) n).app S ≫
        (((F ⋙ G) ⋙ H).rightDerivedCompIso J (n + 1)).hom.app S.obj.X₁ ≫
        J.map (((F ⋙ G).rightDerivedCompIso H (n + 1)).hom.app S.obj.X₁) ≫
        J.map (H.map ((F.rightDerivedCompIso G (n + 1)).hom.app S.obj.X₁)) := by
  rw [← rightDerivedCompIso_three_targets_hom_app F G H J n S.obj.X₃,
    ← rightDerivedCompIso_three_targets_hom_app F G H J (n + 1) S.obj.X₁]
  exact rightDerivedCompIso_hom_connecting_app F ((G ⋙ H) ⋙ J) n S

/-- Changing the last target commutes with the three comparisons, without an Iso premise. -/
@[reassoc]
theorem rightDerivedCompIso_three_targets_naturality_last
    (J' : A ⥤ B) [J'.Additive] [PreservesFiniteLimits J'] [PreservesFiniteColimits J']
    (τ : J ⟶ J') (n : ℕ) (X : C) :
    (NatTrans.rightDerived (whiskerLeft ((F ⋙ G) ⋙ H) τ) n).app X ≫
        (((F ⋙ G) ⋙ H).rightDerivedCompIso J' n).hom.app X ≫
        J'.map (((F ⋙ G).rightDerivedCompIso H n).hom.app X) ≫
        J'.map (H.map ((F.rightDerivedCompIso G n).hom.app X)) =
      (((F ⋙ G) ⋙ H).rightDerivedCompIso J n).hom.app X ≫
        J.map (((F ⋙ G).rightDerivedCompIso H n).hom.app X) ≫
        J.map (H.map ((F.rightDerivedCompIso G n).hom.app X)) ≫
        τ.app (H.obj (G.obj ((F.rightDerived n).obj X))) := by
  rw [← rightDerivedCompIso_three_targets_hom_app F G H J' n X,
    ← rightDerivedCompIso_three_targets_hom_app F G H J n X]
  exact rightDerivedCompIso_hom_naturality_target_app F ((G ⋙ H) ⋙ J)
    ((G ⋙ H) ⋙ J') (whiskerLeft (G ⋙ H) τ) n X

/-- An arbitrary source map is read through the same resolution and three comparisons. -/
@[reassoc]
theorem rightDerivedCompIso_three_targets_source_reader
    (P : C ⥤ B) [P.Additive] (α : P ⟶ F ⋙ ((G ⋙ H) ⋙ J)) (n : ℕ) (X : C) :
    let I := injectiveResolution X
    let K := (F.mapHomologicalComplex (.up ℕ)).obj I.cocomplex
    let e := (HomologicalComplex.mapHomologyFunctorIso
      (c := .up ℕ) n ((G ⋙ H) ⋙ J)).app K
    (I.isoRightDerivedObj P n).inv ≫ (NatTrans.rightDerived α n).app X ≫
        (((F ⋙ G) ⋙ H).rightDerivedCompIso J n).hom.app X ≫
        J.map (((F ⋙ G).rightDerivedCompIso H n).hom.app X) ≫
        J.map (H.map ((F.rightDerivedCompIso G n).hom.app X)) =
      HomologicalComplex.homologyMap
          ((NatTrans.mapHomologicalComplex α (.up ℕ)).app I.cocomplex) n ≫
        e.hom ≫ J.map (H.map (G.map (I.isoRightDerivedObj F n).inv)) := by
  dsimp only
  rw [← rightDerivedCompIso_three_targets_hom_app F G H J n X]
  exact rightDerivedCompIso_hom_naturality_functor F ((G ⋙ H) ⋙ J) P α X n

end CategoryTheory.Functor
