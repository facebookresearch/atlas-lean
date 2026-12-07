/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Comma.Over.PullbackChangeOfCategory
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Equifibered

/-! # Slice comparison for a Cartesian natural transformation -/

@[expose] public noncomputable section

open CategoryTheory Limits Opposite

namespace CategoryTheory.Over

universe v u

variable {C D : Type u} [Category.{v} C] [Category.{v} D] [HasPullbacks D]
  {F G : C ⥤ D} (τ : F ⟶ G) (h : τ.Equifibered)

private def sliceComponent {X : C} (A : Over X) :
    (post F).obj A ≅ (pullback (τ.app X)).obj ((post G).obj A) :=
  Over.isoMk (h A.hom).flip.isoPullback (h A.hom).flip.isoPullback_hom_snd

private theorem sliceComponent_fst {X : C} (A : Over X) :
    (sliceComponent τ h A).hom.left ≫ pullback.fst (G.map A.hom) (τ.app X) =
      τ.app A.left := (h A.hom).flip.isoPullback_hom_fst

private theorem sliceComponent_naturality {X : C} {A B : Over X} (k : A ⟶ B) :
    (post F).map k ≫ (sliceComponent τ h B).hom =
      (sliceComponent τ h A).hom ≫ (post G ⋙ pullback (τ.app X)).map k := by
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · simp only [Functor.comp_map, Over.comp_left, Category.assoc]
    erw [sliceComponent_fst, DependentBeckChevalley.overPullbackMap_fst,
      reassoc_of% (sliceComponent_fst τ h A)]
    exact τ.naturality k.left
  · exact (Over.w _).trans (Over.w _).symm

variable [HasPullbacks C] [PreservesLimitsOfShape WalkingCospan F]
  [PreservesLimitsOfShape WalkingCospan G]

local notation "β[" K "," a "," E "]" =>
  NatTrans.app (Cat.Hom₂.toNatTrans (Iso.hom (Pseudofunctor.StrongTrans.naturality
    (postPullbackStrongTrans K) (Quiver.Hom.toLoc (Quiver.Hom.op a))))) E

attribute [local instance] preservesPullbacksOverOfPreservesPullbacks

/-- A Cartesian natural transformation compares `Over.post F` at `X` with `Over.post G`
followed by pullback along `τ.app X`. For each base arrow, the comparison commutes with the
original strong-transformation cells after flattening the two iterated pullbacks and
transporting along the naturality square of `τ`. -/
def cartesianPostPullback :
    { σ : ∀ X : C, post (X := X) F ≅ post G ⋙ pullback (τ.app X) //
      ∀ {X Y : C} (f : X ⟶ Y) (A : Over Y),
        β[F,f,A] ≫ (pullback (F.map f)).map ((σ Y).hom.app A) ≫
          (pullbackComp (F.map f) (τ.app Y)).inv.app ((post G).obj A) ≫
          (pullbackOfHomEqIso (τ.naturality f)).hom.app ((post G).obj A) =
        (σ X).hom.app ((pullback f).obj A) ≫ (pullback (τ.app X)).map (β[G,f,A]) ≫
          (pullbackComp (τ.app X) (G.map f)).inv.app ((post G).obj A) } := by
  let σ : ∀ X : C, post (X := X) F ≅ post G ⋙ pullback (τ.app X) :=
    fun X ↦ NatIso.ofComponents
      (fun A ↦ Over.isoMk (h A.hom).flip.isoPullback (h A.hom).flip.isoPullback_hom_snd)
      (by intro A B k; exact sliceComponent_naturality τ h k)
  have sigma_fst {X : C} (A : Over X) :
      ((σ X).hom.app A).left ≫ pullback.fst (G.map A.hom) (τ.app X) = τ.app A.left :=
    (h A.hom).flip.isoPullback_hom_fst
  have flatten_fst {U V W : D} (a : U ⟶ V) (b : V ⟶ W) (E : Over W) :
      ((pullbackComp a b).inv.app E).left ≫ pullback.fst E.hom (a ≫ b) =
        pullback.fst ((pullback b).obj E).hom a ≫ pullback.fst E.hom b := by
    rw [← pullbackComp_hom_app_fst_fst a b E, ← Category.assoc, ← Over.comp_left,
      Iso.inv_hom_id_app, Over.id_left, Category.id_comp]
    rfl
  refine ⟨σ, ?_⟩
  intro X Y f A
  change (overPostPullbackIso F f).hom.app A ≫ (pullback (F.map f)).map ((σ Y).hom.app A) ≫
      (pullbackComp (F.map f) (τ.app Y)).inv.app ((post G).obj A) ≫
      (pullbackOfHomEqIso (τ.naturality f)).hom.app ((post G).obj A) =
    (σ X).hom.app ((pullback f).obj A) ≫
      (pullback (τ.app X)).map ((overPostPullbackIso G f).hom.app A) ≫
      (pullbackComp (τ.app X) (G.map f)).inv.app ((post G).obj A)
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · simp only [Over.comp_left, Category.assoc]
    erw [pullbackOfHomEqIso_hom_fst, flatten_fst, flatten_fst,
      DependentBeckChevalley.overPullbackMap_fst_assoc,
      sigma_fst, overPostPullbackIso_hom_app_left_fst_assoc,
      DependentBeckChevalley.overPullbackMap_fst_assoc,
      overPostPullbackIso_hom_app_left_fst, reassoc_of% (sigma_fst ((pullback f).obj A))]
    exact τ.naturality (pullback.fst A.hom f)
  · exact (Over.w _).trans (Over.w _).symm

end CategoryTheory.Over
