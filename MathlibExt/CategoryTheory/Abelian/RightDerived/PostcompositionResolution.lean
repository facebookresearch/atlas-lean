/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.CompositionNaturality

/-!
# Exact target comparison on a supplied injective resolution

The canonical right-derived postcomposition comparison is computed on any
supplied source injective resolution. The target functor preserves homology;
it need not carry injectives to injectives.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe uC vC uD vD uE vE

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasInjectiveResolutions C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {E : Type uE} [Category.{vE} E] [Abelian E]

/-- The inverse canonical comparison uses the actual supplied source resolution. -/
theorem rightDerivedCompIso_inv_app_resolution (F : C ⥤ D) [F.Additive]
    (H : D ⥤ E) [H.Additive] [H.PreservesHomology]
    {X : C} (I : InjectiveResolution X) (n : ℕ) :
    (F.rightDerivedCompIso H n).inv.app X =
      H.map (I.isoRightDerivedObj F n).hom ≫
        (HomologicalComplex.mapHomologyFunctorIso (c := .up ℕ) n H).inv.app
          ((F.mapHomologicalComplex (.up ℕ)).obj I.cocomplex) ≫
            (I.isoRightDerivedObj (F ⋙ H) n).inv := by
  let R := injectiveResolution X
  let u := InjectiveResolution.desc (𝟙 X) I R
  let RF := (F.mapHomologicalComplex (.up ℕ)).obj R.cocomplex
  let IF := (F.mapHomologicalComplex (.up ℕ)).obj I.cocomplex
  let uf := (F.mapHomologicalComplex (.up ℕ)).map u
  let ug := ((F ⋙ H).mapHomologicalComplex (.up ℕ)).map u
  let rF := R.isoRightDerivedObj F n
  let iF := I.isoRightDerivedObj F n
  let rG := R.isoRightDerivedObj (F ⋙ H) n
  let iG := I.isoRightDerivedObj (F ⋙ H) n
  let B := HomologicalComplex.mapHomologyFunctorIso (c := .up ℕ) n H
  have comm := InjectiveResolution.desc_commutes_zero (𝟙 X) I R
  have hF : rF.hom ≫ homologyMap uf n = iF.hom := by
    simpa only [Functor.map_id, Functor.comp_map, Category.id_comp] using
      (InjectiveResolution.isoRightDerivedObj_hom_naturality
        (𝟙 X) R I u comm F n).symm
  have hG : rG.hom ≫ homologyMap ug n = iG.hom := by
    simpa only [Functor.map_id, Functor.comp_map, Category.id_comp] using
      (InjectiveResolution.isoRightDerivedObj_hom_naturality
        (𝟙 X) R I u comm (F ⋙ H) n).symm
  have hm : (H.mapHomologicalComplex (.up ℕ)).map uf = ug := by
    apply HomologicalComplex.hom_ext
    intro i
    rfl
  have hB : H.map (homologyMap uf n) ≫ B.inv.app IF =
      B.inv.app RF ≫ homologyMap ug n := by
    simpa only [Functor.comp_map, hm] using B.inv.naturality uf
  have hG' : rG.inv ≫ iG.hom = homologyMap ug n := by
    rw [← hG]
    simp only [Iso.inv_hom_id_assoc]
  apply (cancel_mono iG.hom).1
  rw [rightDerivedCompIso_inv_app F H n X]
  change (H.map rF.hom ≫ B.inv.app RF ≫ rG.inv) ≫ iG.hom =
    (H.map iF.hom ≫ B.inv.app IF ≫ iG.inv) ≫ iG.hom
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [hG', ← hB, ← Category.assoc, ← Functor.map_comp, hF]

end CategoryTheory.Functor
