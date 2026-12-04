/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete

/-!
# Pullback of slices as a pseudofunctor

For a category `C` with pullbacks, the slices `Over X` and the pullback functors
`Over.pullback f : Over Y ⥤ Over X` form a pseudofunctor from `LocallyDiscrete Cᵒᵖ` to
`Cat`. Its identity and composition isomorphisms are Mathlib's `Over.pullbackId` and
`Over.pullbackComp`, which are the conjugates of `Over.mapId` and `Over.mapComp` under the
adjunctions `Over.map f ⊣ Over.pullback f`.
-/

@[expose] public section

noncomputable section

namespace CategoryTheory.Over

open Category Limits

universe v u

variable {C : Type u} [Category.{v} C] [HasPullbacks C]

private theorem conjugateEquiv_eqToHom {A B : C} {x y : A ⟶ B} (h : x = y) :
    conjugateEquiv (mapPullbackAdj x) (mapPullbackAdj y) (eqToHom (by rw [h])) =
      eqToHom (by rw [h]) := by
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

/-- Associativity of Mathlib's pullback compositors: for `a : W ⟶ X`, `b : X ⟶ Y` and
`c : Y ⟶ Z`, the composite of `pullbackComp a (b ≫ c)`, `pullbackComp b c` whiskered by
`pullback a`, the functor associator, the inverse of `pullbackComp a b` whiskered by
`pullback c` and the inverse of `pullbackComp (a ≫ b) c` is `eqToHom` of
`a ≫ b ≫ c = (a ≫ b) ≫ c`. -/
theorem pullbackComp_assoc {W X Y Z : C} (a : W ⟶ X) (b : X ⟶ Y) (c : Y ⟶ Z) :
    (pullbackComp a (b ≫ c)).hom ≫ Functor.whiskerRight (pullbackComp b c).hom (pullback a) ≫
        (Functor.associator (pullback c) (pullback b) (pullback a)).hom ≫
          Functor.whiskerLeft (pullback c) (pullbackComp a b).inv ≫
            (pullbackComp (a ≫ b) c).inv =
      eqToHom (by simp) := by
  simp only [pullbackComp, conjugateIsoEquiv_apply_hom, conjugateIsoEquiv_apply_inv,
    Iso.symm_hom, Iso.symm_inv]
  rw [← conjugateEquiv_whiskerLeft _ _ (mapPullbackAdj a),
    ← conjugateEquiv_associator_hom (mapPullbackAdj a) (mapPullbackAdj b) (mapPullbackAdj c),
    ← conjugateEquiv_whiskerRight _ _ (mapPullbackAdj c)]
  simp only [conjugateEquiv_comp]
  convert conjugateEquiv_eqToHom (Category.assoc a b c).symm using 2
  ext E
  simp

/-- Left unitality of Mathlib's pullback compositors: for `c : X ⟶ Y`, the composite of
`pullbackComp c (𝟙 Y)`, `pullbackId` whiskered by `pullback c` and the left unitor is
`eqToHom` of `c ≫ 𝟙 Y = c`. -/
theorem pullbackComp_comp_id {X Y : C} (c : X ⟶ Y) :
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
theorem pullbackComp_id_comp {X Y : C} (c : X ⟶ Y) :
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
      exact pullbackComp_assoc h.unop g.unop f.unop)
    (fun f => by
      apply Cat.Hom₂.ext
      rw [Cat.Hom₂.eqToHom_toNatTrans]
      exact pullbackComp_comp_id f.unop)
    (fun f => by
      apply Cat.Hom₂.ext
      rw [Cat.Hom₂.eqToHom_toNatTrans]
      exact pullbackComp_id_comp f.unop)

end CategoryTheory.Over
