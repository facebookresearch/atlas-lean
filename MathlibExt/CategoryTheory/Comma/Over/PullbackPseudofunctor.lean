/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Adjunction.PullbackAssociativityCoherence
public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete

/-!
# Pullback of slices as a pseudofunctor

For a category `C` with pullbacks, the slices `Over X` and the pullback functors
`Over.pullback f : Over Y ⥤ Over X` form a pseudofunctor from `LocallyDiscrete Cᵒᵖ` to
`Cat`. Its identity and composition isomorphisms are Mathlib's `Over.pullbackId` and
`Over.pullbackComp`. Their unit equations for an arrow `c` need only pullbacks along `c`, and
their associativity is `Over.pullbackComp_associativity`.
-/

@[expose] public section

noncomputable section

namespace CategoryTheory.Over

open Category Limits

universe v u

variable {C : Type u} [Category.{v} C]

attribute [local instance] hasPullback_of_right_iso

private theorem conjugateEquiv_eqToHom {A B : C} {x y : A ⟶ B}
    [HasPullbacksAlong x] [HasPullbacksAlong y] (h : x = y) :
    conjugateEquiv (mapPullbackAdj x) (mapPullbackAdj y) (eqToHom (by subst h; rfl)) =
      eqToHom (by subst h; rfl) := by
  subst h
  simp

private theorem conjugateEquiv_leftUnitor_hom' {A B : Type*} [Category* A] [Category* B]
    {L : A ⥤ B} {R : B ⥤ A} (adj : L ⊣ R) :
    conjugateEquiv (adj.comp Adjunction.id) adj (Functor.rightUnitor L).inv =
      (Functor.leftUnitor R).hom := by
  cat_disch

private theorem conjugateEquiv_rightUnitor_hom' {A B : Type*} [Category* A] [Category* B]
    {L : A ⥤ B} {R : B ⥤ A} (adj : L ⊣ R) :
    conjugateEquiv (Adjunction.id.comp adj) adj (Functor.leftUnitor L).inv =
      (Functor.rightUnitor R).hom := by
  cat_disch

/-- Left unitality of Mathlib's pullback compositors: for `c : X ⟶ Y`, the composite of
`pullbackComp c (𝟙 Y)`, `pullbackId` whiskered by `pullback c` and the left unitor is
`eqToHom` of `c ≫ 𝟙 Y = c`. -/
theorem pullbackComp_comp_id {X Y : C} (c : X ⟶ Y) [HasPullbacksAlong c] :
    (pullbackComp c (𝟙 Y)).hom ≫ Functor.whiskerRight pullbackId.hom (pullback c) ≫
        (Functor.leftUnitor (pullback c)).hom =
      eqToHom (by simp) := by
  simp only [pullbackComp, pullbackId, conjugateIsoEquiv_apply_hom, Iso.symm_hom]
  rw [← conjugateEquiv_whiskerLeft _ _ (mapPullbackAdj c),
    ← conjugateEquiv_leftUnitor_hom' (mapPullbackAdj c)]
  simp only [conjugateEquiv_comp]
  convert conjugateEquiv_eqToHom (Category.comp_id c) using 2
  ext E
  simp

/-- Right unitality of Mathlib's pullback compositors: for `c : X ⟶ Y`, the composite of
`pullbackComp (𝟙 X) c`, `pullbackId` whiskered on the left by `pullback c` and the right
unitor is `eqToHom` of `𝟙 X ≫ c = c`. -/
theorem pullbackComp_id_comp {X Y : C} (c : X ⟶ Y) [HasPullbacksAlong c] :
    (pullbackComp (𝟙 X) c).hom ≫ Functor.whiskerLeft (pullback c) pullbackId.hom ≫
        (Functor.rightUnitor (pullback c)).hom =
      eqToHom (by simp) := by
  simp only [pullbackComp, pullbackId, conjugateIsoEquiv_apply_hom, Iso.symm_hom]
  rw [← conjugateEquiv_whiskerRight _ _ (mapPullbackAdj c),
    ← conjugateEquiv_rightUnitor_hom' (mapPullbackAdj c)]
  simp only [conjugateEquiv_comp]
  convert conjugateEquiv_eqToHom (Category.id_comp c) using 2
  ext E
  simp

private theorem pullbackOfHomEqIso_hom_app {A B : C} {f g : A ⟶ B}
    [HasPullbacksAlong f] [HasPullbacksAlong g] (h : f = g) (E : Over B) :
    (pullbackOfHomEqIso h).hom.app E = eqToHom (by subst h; rfl) := by
  subst h
  apply Over.OverMorphism.ext
  apply pullback.hom_ext <;> simp

private theorem pullbackComp_loop {W X Y Z : C} (a : W ⟶ X) (b : X ⟶ Y) (c : Y ⟶ Z)
    [HasPullbacksAlong a] [HasPullbacksAlong b] [HasPullbacksAlong c] :
    (pullbackComp a (b ≫ c)).hom ≫ Functor.whiskerRight (pullbackComp b c).hom (pullback a) ≫
        (Functor.associator (pullback c) (pullback b) (pullback a)).hom ≫
          Functor.whiskerLeft (pullback c) (pullbackComp a b).inv ≫
            (pullbackComp (a ≫ b) c).inv =
      eqToHom (by simp) := by
  ext E : 2
  have h := pullbackComp_associativity a b c E
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.associator_hom_app,
    Functor.whiskerLeft_app, Category.id_comp, eqToHom_app]
  rw [reassoc_of% h, pullbackAssociator, pullbackOfHomEqIso_hom_app]
  simp

variable [HasPullbacks C]

variable (C) in
/-- The pseudofunctor sending `X` to `Over X` and an arrow `f.op : op Y ⟶ op X` to
`Over.pullback f : Over Y ⥤ Over X`. Its identity isomorphisms are `Over.pullbackId` and its
composition isomorphism for `g.op ≫ f.op` is `Over.pullbackComp f g`. -/
@[simps! obj map mapId mapComp]
def pullbackPseudofunctor : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v, max u v} :=
  LocallyDiscrete.mkPseudofunctor
    (fun X => Cat.of (Over X.unop))
    (fun f => (pullback f.unop).toCatHom)
    (fun _ => Cat.Hom.isoMk pullbackId)
    (fun f g => Cat.Hom.isoMk (pullbackComp g.unop f.unop))
    (fun f g h => by
      apply Cat.Hom₂.ext
      rw [Cat.Hom₂.eqToHom_toNatTrans]
      exact pullbackComp_loop h.unop g.unop f.unop)
    (fun f => by
      apply Cat.Hom₂.ext
      rw [Cat.Hom₂.eqToHom_toNatTrans]
      exact pullbackComp_comp_id f.unop)
    (fun f => by
      apply Cat.Hom₂.ext
      rw [Cat.Hom₂.eqToHom_toNatTrans]
      exact pullbackComp_id_comp f.unop)

end CategoryTheory.Over
