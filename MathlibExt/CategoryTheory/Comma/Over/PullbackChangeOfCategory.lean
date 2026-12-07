/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Comma.Over.PullbackPseudofunctor
public import MathlibExt.CategoryTheory.Comma.Over.OverPostFiniteProducts
public import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo

/-! # Change of category for the slice pullback pseudofunctor

A pullback-preserving functor acts by postcomposition on the slices. The comparison for an
arrow is the canonical preservation isomorphism of the chosen pullbacks. Its unit and
composition equations compare the original slice unit and compositors.
-/

@[expose] public noncomputable section

open CategoryTheory Limits Opposite Bicategory

namespace CategoryTheory.Over

universe v u

variable {C D : Type u} [Category.{v} C] [Category.{v} D] [HasPullbacks C] [HasPullbacks D]
  (F : C ⥤ D) [PreservesLimitsOfShape WalkingCospan F]

attribute [local instance] preservesPullbacksOverOfPreservesPullbacks hasPullback_of_right_iso

private theorem transport_hom {X Y : D} {f g : X ⟶ Y} (e : f = g) (A : Over Y) :
    (pullbackOfHomEqIso e).hom.app A =
      eqToHom (congrArg (fun t : X ⟶ Y ↦ (pullback t).obj A) e) := by
  subst g
  apply Over.OverMorphism.ext
  apply pullback.hom_ext <;> simp

omit [HasPullbacks C] [HasPullbacks D] in
private theorem change_id (X : C) (A : Over X) :
    (overPostPullbackIso F (𝟙 X)).hom.app A ≫
        (pullbackOfHomEqIso (F.map_id X)).hom.app ((post F).obj A) ≫
          pullbackId.hom.app ((post F).obj A) =
      (post F).map (pullbackId.hom.app A) := by
  apply Over.OverMorphism.ext
  simp only [Over.comp_left, pullbackId_hom_app_left]
  erw [pullbackOfHomEqIso_hom_fst, overPostPullbackIso_hom_app_left_fst]
  change F.map _ = F.map (pullbackId.hom.app A).left
  rw [pullbackId_hom_app_left]

private theorem change_comp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) (A : Over Z) :
    (overPostPullbackIso F (f ≫ g)).hom.app A ≫
        (pullbackOfHomEqIso (F.map_comp f g)).hom.app ((post F).obj A) ≫
          (pullbackComp (F.map f) (F.map g)).hom.app ((post F).obj A) =
      (post F).map ((pullbackComp f g).hom.app A) ≫
        (overPostPullbackIso F f).hom.app ((pullback g).obj A) ≫
          (pullback (F.map f)).map ((overPostPullbackIso F g).hom.app A) := by
  let A' := (post F).obj A
  let B' := (pullback (F.map g)).obj A'
  have ext₂ {S : Over (F.obj X)} {l r : S ⟶ (pullback (F.map f)).obj B'}
      (e : l.left ≫ pullback.fst B'.hom (F.map f) ≫ pullback.fst A'.hom (F.map g) =
        r.left ≫ pullback.fst B'.hom (F.map f) ≫ pullback.fst A'.hom (F.map g)) : l = r := by
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · apply pullback.hom_ext
      · simpa only [Category.assoc] using e
      · have hp : pullback.fst B'.hom (F.map f) ≫ B'.hom =
            pullback.snd B'.hom (F.map f) ≫ F.map f := pullback.condition
        simp only [Category.assoc]
        change l.left ≫ pullback.fst B'.hom (F.map f) ≫ B'.hom =
          r.left ≫ pullback.fst B'.hom (F.map f) ≫ B'.hom
        rw [hp]
        have hw := (Over.w l).trans (Over.w r).symm
        change l.left ≫ pullback.snd B'.hom (F.map f) =
          r.left ≫ pullback.snd B'.hom (F.map f) at hw
        simpa only [← Category.assoc] using congrArg (· ≫ F.map f) hw
    · exact (Over.w l).trans (Over.w r).symm
  apply ext₂
  simp only [A', B', Over.comp_left, Category.assoc, Over.pullback_obj_hom]
  erw [pullbackComp_hom_app_fst_fst, pullbackOfHomEqIso_hom_fst,
    overPostPullbackIso_hom_app_left_fst,
    DependentBeckChevalley.overPullbackMap_fst_assoc,
    overPostPullbackIso_hom_app_left_fst,
    overPostPullbackIso_hom_app_left_fst_assoc]
  change F.map (pullback.fst A.hom (f ≫ g)) = F.map _ ≫ F.map _ ≫ F.map _
  rw [← F.map_comp, ← F.map_comp]
  exact congrArg F.map (pullbackComp_hom_app_fst_fst f g A).symm

private theorem map_eq_transport {X Y : D} {f g : X ⟶ Y} (e : f = g) (A : Over Y) :
    ((pullbackPseudofunctor D).map₂ (eqToHom (X := f.op.toLoc) (Y := g.op.toLoc)
      (congrArg (fun t : X ⟶ Y ↦ t.op.toLoc) e))).toNatTrans.app A =
      (pullbackOfHomEqIso e).hom.app A := by
  subst g
  rw [eqToHom_refl, PrelaxFunctor.map₂_id]
  exact (Cat.Hom₂.id_app ((pullbackPseudofunctor D).map f.op.toLoc) A).trans
    (transport_hom (f := f) rfl A).symm

/-- A pullback-preserving functor induces a strong transformation from slice pullback to slice
pullback after change of base category. Its components are `Over.post F`; its naturality
isomorphisms are the original pullback-preservation comparisons. -/
def postPullbackStrongTrans : Pseudofunctor.StrongTrans (pullbackPseudofunctor C)
    (F.op.toPseudofunctor.comp (pullbackPseudofunctor D)) where
  app X := (post (X := X.as.unop) F).toCatHom
  naturality f := Cat.Hom.isoMk (overPostPullbackIso F f.as.unop)
  naturality_naturality η := by
    have e := obj_ext_of_isDiscrete η
    subst e
    obtain rfl : η = 𝟙 _ := Subsingleton.elim _ _
    simp only [PrelaxFunctor.map₂_id]
    bicategory
  naturality_id X := by
    apply Cat.Hom₂.ext
    ext A
    change (overPostPullbackIso F (𝟙 X.as.unop)).hom.app A ≫
        (((pullbackPseudofunctor D).map₂ (eqToHom (congrArg
          (fun t : F.obj X.as.unop ⟶ F.obj X.as.unop ↦ t.op.toLoc)
          (F.map_id X.as.unop)))).toNatTrans.app ((post F).obj A) ≫
          pullbackId.hom.app ((post F).obj A)) =
      (post F).map (pullbackId.hom.app A) ≫ 𝟙 _ ≫ 𝟙 _
    simp only [Category.comp_id]
    rw [map_eq_transport (F.map_id X.as.unop)]
    exact change_id F X.as.unop A
  naturality_comp f g := by
    apply Cat.Hom₂.ext
    ext A
    change (overPostPullbackIso F (g.as.unop ≫ f.as.unop)).hom.app A ≫
        (((pullbackPseudofunctor D).map₂ (eqToHom (congrArg
          (fun t : F.obj _ ⟶ F.obj _ ↦ t.op.toLoc)
          (F.map_comp g.as.unop f.as.unop)))).toNatTrans.app ((post F).obj A) ≫
        (pullbackComp (F.map g.as.unop) (F.map f.as.unop)).hom.app ((post F).obj A)) =
      (post F).map ((pullbackComp g.as.unop f.as.unop).hom.app A) ≫ 𝟙 _ ≫
        (overPostPullbackIso F g.as.unop).hom.app ((pullback f.as.unop).obj A) ≫ 𝟙 _ ≫
          (pullback (F.map g.as.unop)).map ((overPostPullbackIso F f.as.unop).hom.app A) ≫ 𝟙 _
    simp only [Category.id_comp, Category.comp_id]
    rw [map_eq_transport (F.map_comp g.as.unop f.as.unop)]
    exact change_comp F g.as.unop f.as.unop A

end CategoryTheory.Over
