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
public import MathlibExt.CategoryTheory.Bicategory.Pasting.Naturality

/-!
# Complete conjugation words and transport by component isomorphisms

These word and tensor-Iso calculations retain the supplied equivalence's unit,
counit, forward and inverse maps. They are extracted from the identity-end
comparison implementations into a neutral bicategory API.
-/

@[expose] public section

namespace CategoryTheory.Bicategory

open CategoryTheory Category MonoidalCategory
open scoped Bicategory

namespace EndConjugation

/-- A four-object word inside the inverse-conjugation shell. -/
def conjugationWord
    {B : Type*} [Bicategory B]
    {q l : B} (e : q ≌ l)
    (U V U' V' : l ⟶ l)
    (phi : U ≫ V ⟶ U' ≫ V') :
    let J := Bicategory.EndConjugation.invConjugationFunctor e
    J.obj U ⊗ J.obj V ⟶ J.obj U' ⊗ J.obj V' :=
  let J := Bicategory.EndConjugation.invConjugationFunctor e
  (Bicategory.EndConjugation.conjugationMuIso e.symm U V).hom ≫
    (J.map phi ≫
      (Bicategory.EndConjugation.conjugationMuIso e.symm U' V').inv)

/-- Bundled complete inverse-conjugation word. -/
noncomputable def conjugationWordIso
    {B : Type*} [Bicategory B]
    {q l : B} (e : q ≌ l)
    (U V U' V' : l ⟶ l)
    (phi : U ≫ V ≅ U' ≫ V') :
    let J := Bicategory.EndConjugation.invConjugationFunctor e
    J.obj U ⊗ J.obj V ≅ J.obj U' ⊗ J.obj V' :=
  let J := Bicategory.EndConjugation.invConjugationFunctor e
  Bicategory.EndConjugation.conjugationMuIso e.symm U V ≪≫
    (J.mapIso phi ≪≫
      (Bicategory.EndConjugation.conjugationMuIso e.symm U' V').symm)

/-- Hom projection of the bundled complete inverse-conjugation word. -/
theorem conjugationWordIso_hom
    {B : Type*} [Bicategory B]
    {q l : B} (e : q ≌ l)
    (U V U' V' : l ⟶ l)
    (phi : U ≫ V ≅ U' ≫ V') :
    (conjugationWordIso e U V U' V' phi).hom =
      conjugationWord e U V U' V' phi.hom := by
  rfl

/-- Early reusable core for conjugation-word naturality under component Isos. -/
theorem conjugationWord_iso_naturality
    {B : Type*} [Bicategory B] {q l : B} (e : q ≌ l)
    {U V U' V' U₀ V₀ U₀' V₀' : l ⟶ l}
    (iU : U ≅ U₀) (iV : V ≅ V₀)
    (iU' : U' ≅ U₀') (iV' : V' ≅ V₀')
    (φ : U ≫ V ⟶ U' ≫ V')
    (ψ : U₀ ≫ V₀ ⟶ U₀' ≫ V₀')
    (h : (MonoidalCategory.tensorIso iU iV).hom ≫ ψ =
      φ ≫ (MonoidalCategory.tensorIso iU' iV').hom) :
    conjugationWord e U V U' V' φ =
      (MonoidalCategory.tensorIso
          ((Bicategory.EndConjugation.invConjugationFunctor e).mapIso iU)
          ((Bicategory.EndConjugation.invConjugationFunctor e).mapIso iV)).hom ≫
        (conjugationWord e U₀ V₀ U₀' V₀' ψ ≫
          (MonoidalCategory.tensorIso
            ((Bicategory.EndConjugation.invConjugationFunctor e).mapIso iU')
            ((Bicategory.EndConjugation.invConjugationFunctor e).mapIso iV')).inv) := by
  let J := Bicategory.EndConjugation.invConjugationFunctor e
  let _ : J.Monoidal :=
    Bicategory.EndConjugation.conjugationMonoidal e.symm
  let μ := fun X Y =>
    Bicategory.EndConjugation.conjugationMuIso e.symm X Y
  let s := MonoidalCategory.tensorIso (J.mapIso iU) (J.mapIso iV)
  let t := MonoidalCategory.tensorIso (J.mapIso iU') (J.mapIso iV')
  have hs := Functor.LaxMonoidal.μ_natural J iU.hom iV.hom
  have hs' : s.hom ≫ (μ U₀ V₀).hom =
      (μ U V).hom ≫ J.map (MonoidalCategory.tensorIso iU iV).hom := by
    exact hs
  have ht := Functor.LaxMonoidal.μ_natural J iU'.hom iV'.hom
  have htIso : t ≪≫ μ U₀' V₀' =
      μ U' V' ≪≫ J.mapIso
        (MonoidalCategory.tensorIso iU' iV') := by
    apply Iso.ext
    exact ht
  have ht' := congrArg Iso.inv htIso
  have hsRaw :
      (J.map iU.hom ⊗ₘ J.map iV.hom) ≫
          (Bicategory.EndConjugation.conjugationMuIso
            e.symm U₀ V₀).hom =
        (Bicategory.EndConjugation.conjugationMuIso
            e.symm U V).hom ≫
          J.map (MonoidalCategory.tensorIso iU iV).hom := by
    exact hs'
  have htRaw :
      (Bicategory.EndConjugation.conjugationMuIso
          e.symm U₀' V₀').inv ≫
          (J.map iU'.inv ⊗ₘ J.map iV'.inv) =
        J.map (MonoidalCategory.tensorIso iU' iV').inv ≫
          (Bicategory.EndConjugation.conjugationMuIso
            e.symm U' V').inv := by
    set_option backward.isDefEq.respectTransparency false in
    set_option backward.isDefEq.respectTransparency.types false in
      change (μ U₀' V₀').inv ≫ t.inv =
        (J.mapIso (MonoidalCategory.tensorIso iU' iV')).inv ≫
          (μ U' V').inv at ht'
      dsimp only [t, μ] at ht'
      simpa only [Functor.mapIso_inv,
        MonoidalCategory.tensorIso_inv] using ht'
  let ti := MonoidalCategory.tensorIso iU' iV'
  have hCancel : J.map φ ≫ (J.map ti.hom ≫ J.map ti.inv) =
      J.map φ := by
    rw [← J.map_comp]
    simp only [Iso.hom_inv_id, Functor.map_id,
      Category.comp_id]
  set_option backward.isDefEq.respectTransparency false in
  set_option backward.isDefEq.respectTransparency.types false in
    dsimp only [conjugationWord]
    simp only [MonoidalCategory.tensorIso_hom,
      MonoidalCategory.tensorIso_inv,
      Functor.mapIso_hom, Functor.mapIso_inv]
    dsimp only [J] at hsRaw htRaw ⊢
    simp only [Category.assoc]
    rw [reassoc_of% hsRaw]
    rw [← Functor.map_comp_assoc]
    rw [h]
    rw [Functor.map_comp_assoc]
    rw [htRaw]
    dsimp only [ti] at hCancel
    rw [reassoc_of% hCancel]

end EndConjugation

end CategoryTheory.Bicategory
