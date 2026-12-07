/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DerivedTensor.ModuleFactory
public import Mathlib.Algebra.Homology.Embedding.Extend

/-!
# Coefficient functors commute with extension

An additive module functor sends zero objects to zero objects. It therefore commutes,
up to the actual degreewise extension identifications, with extension of a nonnegative
chain complex by degree negation. The comparison does not require preservation of homology.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u

namespace ModuleCat.DerivedTensor

variable {R : Type u} [CommRing R]

private def mapExtensionComponentIso
    (F : ModuleCat.{u} R ⥤ ModuleCat.{u} R) [F.Additive]
    (K : ChainComplex (ModuleCat.{u} R) ℕ) (j : ℤ) :
    F.obj ((K.extend ComplexShape.embeddingDownNat).X j) ≅
      (((F.mapHomologicalComplex (ComplexShape.down ℕ)).obj K).extend
        ComplexShape.embeddingDownNat).X j :=
  if hj : ∃ n : ℕ, ComplexShape.embeddingDownNat.f n = j then
    let n := Classical.choose hj
    let h := Classical.choose_spec hj
    F.mapIso (K.extendXIso ComplexShape.embeddingDownNat h) ≪≫
      (((F.mapHomologicalComplex (ComplexShape.down ℕ)).obj K).extendXIso
        ComplexShape.embeddingDownNat h).symm
  else
    (F.map_isZero (K.isZero_extend_X ComplexShape.embeddingDownNat j
      (fun n h => hj ⟨n, h⟩))).iso
      (((F.mapHomologicalComplex (ComplexShape.down ℕ)).obj K).isZero_extend_X
        ComplexShape.embeddingDownNat j (fun n h => hj ⟨n, h⟩))

private lemma mapExtensionComponentIso_hom
    (F : ModuleCat.{u} R ⥤ ModuleCat.{u} R) [F.Additive]
    (K : ChainComplex (ModuleCat.{u} R) ℕ) (n : ℕ) (j : ℤ)
    (h : ComplexShape.embeddingDownNat.f n = j) :
    (mapExtensionComponentIso F K j).hom =
      F.map (K.extendXIso ComplexShape.embeddingDownNat h).hom ≫
        (((F.mapHomologicalComplex (ComplexShape.down ℕ)).obj K).extendXIso
          ComplexShape.embeddingDownNat h).inv := by
  have hj : ∃ n : ℕ, ComplexShape.embeddingDownNat.f n = j := ⟨n, h⟩
  have hn : Classical.choose hj = n := Option.some.inj
    ((ComplexShape.embeddingDownNat.r_eq_some (Classical.choose_spec hj)).symm.trans
      (ComplexShape.embeddingDownNat.r_eq_some h))
  simp only [mapExtensionComponentIso, dif_pos hj, hn,
    Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom]

/-- Applying an actual additive coefficient functor commutes with actual degree-negated
extension. The isomorphism is built from native image-degree maps and zero objects. -/
def mapExtensionIso (F : ModuleCat.{u} R ⥤ ModuleCat.{u} R) [F.Additive]
    (K : ChainComplex (ModuleCat.{u} R) ℕ) :
    (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj (K.extend ComplexShape.embeddingDownNat) ≅
      ((F.mapHomologicalComplex (ComplexShape.down ℕ)).obj K).extend
        ComplexShape.embeddingDownNat :=
  HomologicalComplex.Hom.isoOfComponents (fun j => mapExtensionComponentIso F K j)
    (fun i j _ => by
      by_cases hi : ∃ n : ℕ, ComplexShape.embeddingDownNat.f n = i
      · obtain ⟨n, hn⟩ := hi
        by_cases hj : ∃ m : ℕ, ComplexShape.embeddingDownNat.f m = j
        · obtain ⟨m, hm⟩ := hj
          rw [mapExtensionComponentIso_hom F K n i hn,
            mapExtensionComponentIso_hom F K m j hm]
          change (F.map _ ≫ _) ≫
              (((F.mapHomologicalComplex (ComplexShape.down ℕ)).obj K).extend
                ComplexShape.embeddingDownNat).d i j =
            F.map ((K.extend ComplexShape.embeddingDownNat).d i j) ≫ (F.map _ ≫ _)
          rw [HomologicalComplex.extend_d_eq _ ComplexShape.embeddingDownNat hn hm,
            K.extend_d_eq ComplexShape.embeddingDownNat hn hm]
          simp only [Functor.map_comp, Category.assoc, Iso.inv_hom_id_assoc,
            ← Functor.mapIso_hom, ← Functor.mapIso_inv, Iso.inv_hom_id_assoc]
        · exact (((F.mapHomologicalComplex (ComplexShape.down ℕ)).obj K).isZero_extend_X
            ComplexShape.embeddingDownNat j (fun m h => hj ⟨m, h⟩)).eq_of_tgt _ _
      · exact (F.map_isZero (K.isZero_extend_X ComplexShape.embeddingDownNat i
          (fun n h => hi ⟨n, h⟩))).eq_of_src _ _)

/-- The actual extension comparison respects a coefficient transformation between additive
functors. The equation is checked on actual image-degree maps and zero targets. -/
theorem mapExtensionIso_coefficient_naturality
    {F G : ModuleCat.{u} R ⥤ ModuleCat.{u} R} [F.Additive] [G.Additive]
    (α : F ⟶ G) (K : ChainComplex (ModuleCat.{u} R) ℕ) :
    (NatTrans.mapHomologicalComplex α (ComplexShape.up ℤ)).app
        (K.extend ComplexShape.embeddingDownNat) ≫ (mapExtensionIso G K).hom =
      (mapExtensionIso F K).hom ≫ HomologicalComplex.extendMap
        ((NatTrans.mapHomologicalComplex α (ComplexShape.down ℕ)).app K)
        ComplexShape.embeddingDownNat := by
  ext j
  by_cases hj : ∃ n : ℕ, ComplexShape.embeddingDownNat.f n = j
  · obtain ⟨n, hn⟩ := hj
    change α.app ((K.extend ComplexShape.embeddingDownNat).X j) ≫
        (mapExtensionComponentIso G K j).hom =
      (mapExtensionComponentIso F K j).hom ≫
        (HomologicalComplex.extendMap
          ((NatTrans.mapHomologicalComplex α (ComplexShape.down ℕ)).app K)
          ComplexShape.embeddingDownNat).f j
    rw [mapExtensionComponentIso_hom F K n j hn,
      mapExtensionComponentIso_hom G K n j hn,
      HomologicalComplex.extendMap_f _ ComplexShape.embeddingDownNat hn]
    change α.app _ ≫ (G.map _ ≫ _) = (F.map _ ≫ _) ≫ (_ ≫ α.app _ ≫ _)
    rw [Category.assoc, ← α.naturality_assoc]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
  · exact (((G.mapHomologicalComplex (ComplexShape.down ℕ)).obj K).isZero_extend_X
      ComplexShape.embeddingDownNat j (fun n h => hj ⟨n, h⟩)).eq_of_tgt _ _

/-- The extension comparison also respects an actual map of the projective complexes.
No quasi-isomorphism or preservation-of-homology hypothesis is required. -/
theorem mapExtensionIso_object_naturality
    (F : ModuleCat.{u} R ⥤ ModuleCat.{u} R) [F.Additive]
    {K L : ChainComplex (ModuleCat.{u} R) ℕ} (φ : K ⟶ L) :
    (F.mapHomologicalComplex (ComplexShape.up ℤ)).map
        (HomologicalComplex.extendMap φ ComplexShape.embeddingDownNat) ≫
      (mapExtensionIso F L).hom =
    (mapExtensionIso F K).hom ≫ HomologicalComplex.extendMap
      ((F.mapHomologicalComplex (ComplexShape.down ℕ)).map φ)
      ComplexShape.embeddingDownNat := by
  ext j
  by_cases hj : ∃ n : ℕ, ComplexShape.embeddingDownNat.f n = j
  · obtain ⟨n, hn⟩ := hj
    change F.map ((HomologicalComplex.extendMap φ ComplexShape.embeddingDownNat).f j) ≫
        (mapExtensionComponentIso F L j).hom =
      (mapExtensionComponentIso F K j).hom ≫
        (HomologicalComplex.extendMap
          ((F.mapHomologicalComplex (ComplexShape.down ℕ)).map φ)
          ComplexShape.embeddingDownNat).f j
    rw [mapExtensionComponentIso_hom F K n j hn,
      mapExtensionComponentIso_hom F L n j hn,
      HomologicalComplex.extendMap_f φ ComplexShape.embeddingDownNat hn,
      HomologicalComplex.extendMap_f _ ComplexShape.embeddingDownNat hn]
    simp only [Functor.map_comp, Category.assoc, Iso.inv_hom_id_assoc,
      ← Functor.mapIso_hom, ← Functor.mapIso_inv, Iso.inv_hom_id_assoc]
  · exact (((F.mapHomologicalComplex (ComplexShape.down ℕ)).obj L).isZero_extend_X
      ComplexShape.embeddingDownNat j (fun n h => hj ⟨n, h⟩)).eq_of_tgt _ _

/-- Extension and any fixed additive coefficient functor commute naturally in the actual
chain complex. This is a complex isomorphism, constructed before localization. -/
def mapExtensionNatIso (F : ModuleCat.{u} R ⥤ ModuleCat.{u} R) [F.Additive] :
    ComplexShape.embeddingDownNat.extendFunctor (ModuleCat.{u} R) ⋙
        F.mapHomologicalComplex (ComplexShape.up ℤ) ≅
      F.mapHomologicalComplex (ComplexShape.down ℕ) ⋙
        ComplexShape.embeddingDownNat.extendFunctor (ModuleCat.{u} R) :=
  NatIso.ofComponents (mapExtensionIso F)
    (fun {K L} φ => mapExtensionIso_object_naturality F φ)

/-- Actual coefficientwise tensoring and extension commute naturally in the coefficient module. -/
def coefficientMapExtensionNatIso (K : ChainComplex (ModuleCat.{u} R) ℕ) :
    coefficientComplexFamily (ComplexShape.up ℤ) (K.extend ComplexShape.embeddingDownNat) ≅
      coefficientComplexFamily (ComplexShape.down ℕ) K ⋙
        ComplexShape.embeddingDownNat.extendFunctor (ModuleCat.{u} R) :=
  NatIso.ofComponents
    (fun N => mapExtensionIso ((curriedTensor (ModuleCat.{u} R)).flip.obj N) K)
    (fun {N N'} g => mapExtensionIso_coefficient_naturality
      ((curriedTensor (ModuleCat.{u} R)).flip.map g) K)

end ModuleCat.DerivedTensor
