/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Subobject.BoundarySumCompositionCoherence
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Subobject
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Tactic

/-!
# A nonzero boundary sum and its scaled coordinate

The boundary family is2Z/3Z. The two raw units give the actual sum coordinate5;
precomposition by multiplication by2 gives10. Readers use the mapped ambient
inclusion, and the direct versus iterated comparison is constructed through
forgetting scalars and the identity functor.
-/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits

namespace MathlibExtTest.BoundarySumComposition

private abbrev C := ModuleCat.{0} ℤ
private abbrev D := AddCommGrpCat.{0}
private abbrev Z : C := ModuleCat.of ℤ ℤ
private def mult (k : ℤ) : Z ⟶ Z := ModuleCat.ofHom (k • LinearMap.id)
private def U (k : ℤ) : Subobject Z :=
  (ModuleCat.subobjectModule Z).symm (LinearMap.range (mult k).hom)
private def boundary (i : Fin 2) : Subobject Z := U (if i = 0 then 2 else 3)
private abbrev E (i : Fin 2) : C := boundary i
private abbrev a (i : Fin 2) : E i ⟶ Z := (boundary i).arrow
private abbrev F : C ⥤ D := forget₂ C D
private abbrev G : D ⥤ D := 𝟭 D

private instance rangeSubtypeMono (k : ℤ) :
    Mono (ModuleCat.ofHom (LinearMap.range (mult k).hom).subtype) :=
  ModuleCat.mono_as_hom'_subtype (LinearMap.range (mult k).hom)
private def intoU (k : ℤ) : Z ⟶ (U k : C) :=
  ModuleCat.ofHom (mult k).hom.rangeRestrict ≫
    (Subobject.underlyingIso (ModuleCat.ofHom (LinearMap.range (mult k).hom).subtype)).inv
private lemma intoU_arrow (k : ℤ) : intoU k ≫ (U k).arrow = mult k := by
  change
    (ModuleCat.ofHom (mult k).hom.rangeRestrict ≫
      (Subobject.underlyingIso (ModuleCat.ofHom (LinearMap.range (mult k).hom).subtype)).inv) ≫
      (Subobject.mk (ModuleCat.ofHom (LinearMap.range (mult k).hom).subtype)).arrow = mult k
  rw [Category.assoc, Subobject.underlyingIso_arrow]
  apply ModuleCat.hom_ext
  ext x
  rfl

private def rawCoproduct : Z ⟶ ∐ E :=
  intoU 2 ≫ Sigma.ι E 0 + intoU 3 ≫ Sigma.ι E 1
private lemma rawCoproduct_sum : rawCoproduct ≫ Subobject.familySumMap E a = mult 5 := by
  rw [rawCoproduct, Preadditive.add_comp, Category.assoc, Category.assoc]
  rw [Subobject.familySumMap, Sigma.ι_desc, Sigma.ι_desc, intoU_arrow, intoU_arrow]
  apply ModuleCat.hom_ext
  ext x
  simp only [mult, ModuleCat.hom_add, ModuleCat.hom_ofHom, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]
  ring

private def raw : Z ⟶ (Subobject.arrowSum E a : C) :=
  rawCoproduct ≫ factorThruImage (Subobject.familySumMap E a) ≫
    (Subobject.arrowSumIsoImage E a).inv
private lemma raw_arrow : raw ≫ (Subobject.arrowSum E a).arrow = mult 5 := by
  have hi : (Subobject.arrowSumIsoImage E a).inv ≫ (Subobject.arrowSum E a).arrow =
      image.ι (Subobject.familySumMap E a) := by
    rw [← Subobject.arrowSumIsoImage_arrow, Iso.inv_hom_id_assoc]
  rw [raw, Category.assoc, Category.assoc, hi, ← Category.assoc, image.fac]
  exact rawCoproduct_sum

private def direct := (Functor.preservedFamilySumIso (F ⋙ G) E a).hom
private def iterated := G.map (Functor.preservedFamilySumIso F E a).hom ≫
  (Functor.preservedFamilySumIso G (fun i => F.obj (E i)) (fun i => F.map (a i))).hom
private def reader :=
  (Subobject.arrowSum (fun i => G.obj (F.obj (E i))) (fun i => G.map (F.map (a i)))).arrow

private lemma read_raw : (F ⋙ G).map raw ≫ iterated ≫ reader = (F ⋙ G).map (mult 5) := by
  change (F ⋙ G).map raw ≫
    ((G.map (Functor.preservedFamilySumIso F E a).hom ≫
      (Functor.preservedFamilySumIso G (fun i => F.obj (E i)) (fun i => F.map (a i))).hom) ≫
        (Subobject.arrowSum (fun i => G.obj (F.obj (E i)))
          (fun i => G.map (F.map (a i)))).arrow) = _
  rw [Functor.preservedFamilySumIso_comp_arrow, ← Functor.map_comp, raw_arrow]

example : (reader.hom ((iterated).hom (((F ⋙ G).map raw).hom 1))) = (5 : ℤ) := by
  have hv := congrArg (fun f => f.hom 1) read_raw
  simpa only [AddCommGrpCat.hom_comp, AddMonoidHom.comp_apply, F, G,
    Functor.comp_map, Functor.id_map, mult] using hv

example : (reader.hom ((direct).hom (((F ⋙ G).map (mult 2 ≫ raw)).hom 1))) = (10 : ℤ) := by
  have hd : direct = iterated := Functor.preservedFamilySumIso_comp_hom F G E a
  have h := congrArg (fun f => (F ⋙ G).map (mult 2) ≫ f) read_raw
  have hv := congrArg (fun f => f.hom 1) h
  rw [hd]
  simpa only [Functor.map_comp, Category.assoc, AddCommGrpCat.hom_comp,
    AddMonoidHom.comp_apply, F, G, Functor.comp_map, Functor.id_map, mult] using hv

end MathlibExtTest.BoundarySumComposition
