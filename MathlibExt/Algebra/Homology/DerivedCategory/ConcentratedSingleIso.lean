/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.Algebra.Homology.DerivedCategory.TruncationHomologyIso
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful

/-!
# A concentrated derived object and its original homology

A derived object concentrated in degree `q` identifies with the native single object
on its original `q`th homology. The identification is normalized by the native
single-object homology comparison. Full faithfulness of the single functor gives
naturality and uniqueness of this normalization.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace DerivedCategory

variable {D : Type*} [Category* D] [Abelian D] [HasDerivedCategory D]

private def chosenSingleObject (X : DerivedCategory D) (q : ℤ) [X.IsGE q] [X.IsLE q] : D :=
  Classical.choose (exists_iso_singleFunctor_obj_of_isGE_of_isLE X q)

private def chosenSingleIso (X : DerivedCategory D) (q : ℤ) [X.IsGE q] [X.IsLE q] :
    X ≅ (singleFunctor D q).obj (chosenSingleObject X q) :=
  Classical.choice (Classical.choose_spec (exists_iso_singleFunctor_obj_of_isGE_of_isLE X q))

private def normalizedSingleIso {X : DerivedCategory D} (q : ℤ) (Y : D)
    (e : X ≅ (singleFunctor D q).obj Y) :
    X ≅ (singleFunctor D q).obj ((homologyFunctor D q).obj X) :=
  e ≪≫ (singleFunctor D q).mapIso
    (((singleFunctorCompHomologyFunctorIso D q).app Y).symm ≪≫
      ((homologyFunctor D q).mapIso e).symm)

private theorem normalizedSingleIso_hom {X : DerivedCategory D} (q : ℤ) (Y : D)
    (e : X ≅ (singleFunctor D q).obj Y) :
    (homologyFunctor D q).map (normalizedSingleIso q Y e).hom ≫
        (singleFunctorCompHomologyFunctorIso D q).hom.app
          ((homologyFunctor D q).obj X) = 𝟙 _ := by
  let H := homologyFunctor D q
  let S := singleFunctor D q
  let s := singleFunctorCompHomologyFunctorIso D q
  let a := s.app Y
  let b := a.symm ≪≫ (H.mapIso e).symm
  have h := s.hom.naturality b.hom
  change H.map (S.map b.hom) ≫ s.hom.app (H.obj X) = a.hom ≫ b.hom at h
  change H.map (e.hom ≫ S.map b.hom) ≫ s.hom.app (H.obj X) = 𝟙 _
  rw [H.map_comp, Category.assoc, h]
  simp [b, Category.assoc, ← H.map_comp]

/-- The normalized single-object identification of an actual concentrated object. -/
def homologySingleIso (X : DerivedCategory D) (q : ℤ) [X.IsGE q] [X.IsLE q] :
    X ≅ (singleFunctor D q).obj ((homologyFunctor D q).obj X) :=
  let Y := Classical.choose (exists_iso_singleFunctor_obj_of_isGE_of_isLE X q)
  let e : X ≅ (singleFunctor D q).obj Y :=
    Classical.choice (Classical.choose_spec (exists_iso_singleFunctor_obj_of_isGE_of_isLE X q))
  e ≪≫ (singleFunctor D q).mapIso
    (((singleFunctorCompHomologyFunctorIso D q).app Y).symm ≪≫
      ((homologyFunctor D q).mapIso e).symm)

/-- The single-object identification is the identity on the original homology reader. -/
theorem homologySingleIso_hom_normalization
    (X : DerivedCategory D) (q : ℤ) [X.IsGE q] [X.IsLE q] :
    (homologyFunctor D q).map (homologySingleIso X q).hom ≫
        (singleFunctorCompHomologyFunctorIso D q).hom.app
          ((homologyFunctor D q).obj X) = 𝟙 _ :=
  normalizedSingleIso_hom q (chosenSingleObject X q) (chosenSingleIso X q)

/-- Original homology detects a map from a concentrated derived object to a single object. -/
theorem homologyMap_injective_to_single
    (X : DerivedCategory D) (q : ℤ) [X.IsGE q] [X.IsLE q] (Y : D)
    {f g : X ⟶ (singleFunctor D q).obj Y}
    (h : (homologyFunctor D q).map f = (homologyFunctor D q).map g) : f = g := by
  obtain ⟨Z, ⟨e⟩⟩ := exists_iso_singleFunctor_obj_of_isGE_of_isLE X q
  let S := singleFunctor D q
  let H := homologyFunctor D q
  let s := singleFunctorCompHomologyFunctorIso D q
  let a := S.preimage (e.inv ≫ f)
  let b := S.preimage (e.inv ≫ g)
  have ha : S.map a = e.inv ≫ f := S.map_preimage _
  have hb : S.map b = e.inv ≫ g := S.map_preimage _
  have habH : (S ⋙ H).map a = (S ⋙ H).map b := by
    change H.map (S.map a) = H.map (S.map b)
    rw [ha, hb, H.map_comp, H.map_comp, h]
  have hna := s.hom.naturality a
  have hnb := s.hom.naturality b
  change (S ⋙ H).map a ≫ s.hom.app Y = s.hom.app Z ≫ a at hna
  change (S ⋙ H).map b ≫ s.hom.app Y = s.hom.app Z ≫ b at hnb
  have hab : a = b := by
    apply (cancel_epi (s.hom.app Z)).1
    exact hna.symm.trans ((congrArg (fun m => m ≫ s.hom.app Y) habH).trans hnb)
  apply (cancel_epi e.inv).1
  rw [← ha, ← hb, hab]

/-- The normalized identification is natural for actual maps of concentrated objects. -/
theorem homologySingleIso_hom_naturality
    {X Y : DerivedCategory D} (q : ℤ) [X.IsGE q] [X.IsLE q] [Y.IsGE q] [Y.IsLE q]
    (f : X ⟶ Y) :
    f ≫ (homologySingleIso Y q).hom =
      (homologySingleIso X q).hom ≫ (singleFunctor D q).map ((homologyFunctor D q).map f) := by
  let S := singleFunctor D q
  let H := homologyFunctor D q
  let s := singleFunctorCompHomologyFunctorIso D q
  apply homologyMap_injective_to_single X q (H.obj Y)
  rw [H.map_comp, H.map_comp]
  apply (cancel_mono (s.hom.app (H.obj Y))).1
  have hn := s.hom.naturality (H.map f)
  change H.map (S.map (H.map f)) ≫ s.hom.app (H.obj Y) =
    s.hom.app (H.obj X) ≫ H.map f at hn
  rw [Category.assoc, homologySingleIso_hom_normalization Y q, Category.comp_id,
    Category.assoc, hn, ← Category.assoc, homologySingleIso_hom_normalization X q,
    Category.id_comp]

end DerivedCategory

namespace DerivedCategory.Plus

variable {D : Type*} [Category* D] [Abelian D] [HasDerivedCategory D]

/-- The normalized single-object identification lifted to the native bounded-below category. -/
def homologySingleIso (A : Plus D) (q : ℤ) [A.IsGE q] [A.IsLE q] :
    A ≅ (singleFunctor D q).obj ((homologyFunctor D q).obj A) := by
  haveI : (ι.obj A).IsGE q := (isGE_ι_obj_iff A q).2 inferInstance
  haveI : (ι.obj A).IsLE q := (isLE_ι_obj_iff A q).2 inferInstance
  exact ι.preimageIso (DerivedCategory.homologySingleIso (ι.obj A) q ≪≫
    ((singleFunctorιIso D q).app ((homologyFunctor D q).obj A)).symm)

/-- The lifted normalized identification is natural in the original concentrated objects. -/
theorem homologySingleIso_hom_naturality
    {A B : Plus D} (q : ℤ) [A.IsGE q] [A.IsLE q] [B.IsGE q] [B.IsLE q] (f : A ⟶ B) :
    f ≫ (homologySingleIso B q).hom =
      (homologySingleIso A q).hom ≫ (singleFunctor D q).map ((homologyFunctor D q).map f) := by
  haveI : (ι.obj A).IsGE q := (isGE_ι_obj_iff A q).2 inferInstance
  haveI : (ι.obj A).IsLE q := (isLE_ι_obj_iff A q).2 inferInstance
  haveI : (ι.obj B).IsGE q := (isGE_ι_obj_iff B q).2 inferInstance
  haveI : (ι.obj B).IsLE q := (isLE_ι_obj_iff B q).2 inferInstance
  apply ι.map_injective
  simp only [Functor.map_comp, homologySingleIso, Functor.preimageIso_hom,
    Functor.map_preimage, Iso.trans_hom, Iso.symm_hom]
  have hn := DerivedCategory.homologySingleIso_hom_naturality q (ι.map f)
  have hs := (singleFunctorιIso D q).inv.naturality ((homologyFunctor D q).map f)
  change (DerivedCategory.singleFunctor D q).map ((homologyFunctor D q).map f) ≫
      (singleFunctorιIso D q).inv.app ((homologyFunctor D q).obj B) =
    (singleFunctorιIso D q).inv.app ((homologyFunctor D q).obj A) ≫
      ι.map ((singleFunctor D q).map ((homologyFunctor D q).map f)) at hs
  rw [← Category.assoc, hn, Category.assoc, hs, Category.assoc]

/-- The original one-degree interval identifies with the single object on the original
homology of the untruncated object. -/
def cohomologySliceSingleIso (A : Plus D) (q : ℤ) :
    (cohomologySliceFunctor q).obj A ≅ (singleFunctor D q).obj
      ((homologyFunctor D q).obj A) :=
  homologySingleIso ((cohomologySliceFunctor q).obj A) q ≪≫
    (singleFunctor D q).mapIso ((cohomologySliceHomologyIso q).app A)

/-- The actual single-degree interval identification preserves coefficient maps. -/
theorem cohomologySliceSingleIso_hom_naturality
    {A B : Plus D} (q : ℤ) (f : A ⟶ B) :
    (cohomologySliceFunctor q).map f ≫ (cohomologySliceSingleIso B q).hom =
      (cohomologySliceSingleIso A q).hom ≫
        (singleFunctor D q).map ((homologyFunctor D q).map f) := by
  let S := singleFunctor D q
  have hn := homologySingleIso_hom_naturality q ((cohomologySliceFunctor q).map f)
  have hc := (cohomologySliceHomologyIso q).hom.naturality f
  change (homologyFunctor D q).map ((cohomologySliceFunctor q).map f) ≫
      (cohomologySliceHomologyIso q).hom.app B =
    (cohomologySliceHomologyIso q).hom.app A ≫ (homologyFunctor D q).map f at hc
  change (cohomologySliceFunctor q).map f ≫
      ((homologySingleIso ((cohomologySliceFunctor q).obj B) q).hom ≫
        S.map ((cohomologySliceHomologyIso q).hom.app B)) =
    ((homologySingleIso ((cohomologySliceFunctor q).obj A) q).hom ≫
      S.map ((cohomologySliceHomologyIso q).hom.app A)) ≫
      S.map ((homologyFunctor D q).map f)
  rw [← Category.assoc, hn, Category.assoc, ← S.map_comp, hc, S.map_comp, Category.assoc]

end DerivedCategory.Plus
