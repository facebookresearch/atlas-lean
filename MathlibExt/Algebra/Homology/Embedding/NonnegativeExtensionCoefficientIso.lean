/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import Mathlib.Algebra.Homology.Embedding.ExtendHomology
public import Mathlib.Algebra.Homology.Additive
import Mathlib.Tactic

/-!
# Coefficients and extension of a nonnegative cochain complex

Applying an additive coefficient functor commutes with extending a nonnegative cochain
complex by zero to integer degrees. The comparison uses the native coordinate isomorphisms
in nonnegative degrees and the zero objects in negative degrees. It is natural for the
original cochain maps.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u₁ u₂ v₁ v₂

namespace HomologicalComplex

variable {D : Type u₁} [Category.{v₁} D] [Abelian D]
variable {E : Type u₂} [Category.{v₂} E] [Abelian E]
variable (G : D ⥤ E) [G.Additive]

private def nonnegativeMapExtendXIso (K : CochainComplex D ℕ) (i : ℤ) :
    G.obj ((K.extend ComplexShape.embeddingUpNat).X i) ≅
      (((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj K).extend
        ComplexShape.embeddingUpNat).X i := by
  by_cases hi : 0 ≤ i
  · have hn : ComplexShape.embeddingUpNat.f i.toNat = i := by
      simpa [ComplexShape.embeddingUpNat] using Int.toNat_of_nonneg hi
    exact G.mapIso (K.extendXIso ComplexShape.embeddingUpNat hn) ≪≫
      (((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj K).extendXIso
        ComplexShape.embeddingUpNat hn).symm
  · exact (G.map_isZero (K.isZero_extend_X ComplexShape.embeddingUpNat i
      (fun n => by change (n : ℤ) ≠ i; omega))).iso
      (((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj K).isZero_extend_X
        ComplexShape.embeddingUpNat i (fun n => by change (n : ℤ) ≠ i; omega))

private theorem nonnegativeMapExtendXIso_comm (K : CochainComplex D ℕ)
    (i j : ℤ) (_ : (ComplexShape.up ℤ).Rel i j) :
    G.map ((K.extend ComplexShape.embeddingUpNat).d i j) ≫
        (nonnegativeMapExtendXIso G K j).hom =
      (nonnegativeMapExtendXIso G K i).hom ≫
        (((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj K).extend
          ComplexShape.embeddingUpNat).d i j := by
  by_cases hi : 0 ≤ i
  · by_cases hj : 0 ≤ j
    · have hn : ComplexShape.embeddingUpNat.f i.toNat = i := by
        simpa [ComplexShape.embeddingUpNat] using Int.toNat_of_nonneg hi
      have hm : ComplexShape.embeddingUpNat.f j.toNat = j := by
        simpa [ComplexShape.embeddingUpNat] using Int.toNat_of_nonneg hj
      simp only [nonnegativeMapExtendXIso, dif_pos hi, dif_pos hj,
        Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
      rw [K.extend_d_eq ComplexShape.embeddingUpNat hn hm,
        ((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj K).extend_d_eq
          ComplexShape.embeddingUpNat hn hm, G.map_comp, G.map_comp]
      simp only [Category.assoc, ← G.map_comp, Iso.inv_hom_id_assoc,
        Iso.inv_hom_id, G.map_id, Category.id_comp, Category.comp_id]
    · exact (((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj K).isZero_extend_X
        ComplexShape.embeddingUpNat j (fun n => by change (n : ℤ) ≠ j; omega)).eq_of_tgt _ _
  · exact (G.map_isZero (K.isZero_extend_X ComplexShape.embeddingUpNat i
      (fun n => by change (n : ℤ) ≠ i; omega))).eq_of_src _ _

/-- Additive coefficients commute with the native extension by zero from natural
to integer cochain degrees. -/
def mapNonnegativeExtendIso (K : CochainComplex D ℕ) :
    (G.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (K.extend ComplexShape.embeddingUpNat) ≅
      ((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj K).extend
        ComplexShape.embeddingUpNat :=
  HomologicalComplex.Hom.isoOfComponents (nonnegativeMapExtendXIso G K)
    (fun i j hij => (nonnegativeMapExtendXIso_comm G K i j hij).symm)

/-- The comparison preserves every original nonnegative coordinate. -/
theorem mapNonnegativeExtendIso_hom_f (K : CochainComplex D ℕ) (n : ℕ) :
    (mapNonnegativeExtendIso G K).hom.f (n : ℤ) ≫
        (((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj K).extendXIso
          ComplexShape.embeddingUpNat (by rfl)).hom =
      G.map ((K.extendXIso ComplexShape.embeddingUpNat (by rfl)).hom) := by
  change (nonnegativeMapExtendXIso G K (n : ℤ)).hom ≫ _ = _
  simp [nonnegativeMapExtendXIso]

/-- The extension comparison commutes with the original mapped cochain map. -/
theorem mapNonnegativeExtendIso_hom_naturality {K L : CochainComplex D ℕ} (φ : K ⟶ L) :
    (G.mapHomologicalComplex (ComplexShape.up ℤ)).map
        (extendMap φ ComplexShape.embeddingUpNat) ≫ (mapNonnegativeExtendIso G L).hom =
      (mapNonnegativeExtendIso G K).hom ≫
        extendMap ((G.mapHomologicalComplex (ComplexShape.up ℕ)).map φ)
          ComplexShape.embeddingUpNat := by
  ext i
  change G.map ((extendMap φ ComplexShape.embeddingUpNat).f i) ≫
      (nonnegativeMapExtendXIso G L i).hom =
    (nonnegativeMapExtendXIso G K i).hom ≫
      (extendMap ((G.mapHomologicalComplex (ComplexShape.up ℕ)).map φ)
        ComplexShape.embeddingUpNat).f i
  by_cases hi : 0 ≤ i
  · have hn : ComplexShape.embeddingUpNat.f i.toNat = i := by
      simpa [ComplexShape.embeddingUpNat] using Int.toNat_of_nonneg hi
    simp only [nonnegativeMapExtendXIso, dif_pos hi,
      Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
    rw [extendMap_f φ ComplexShape.embeddingUpNat hn,
      extendMap_f ((G.mapHomologicalComplex (ComplexShape.up ℕ)).map φ)
        ComplexShape.embeddingUpNat hn, G.map_comp, G.map_comp]
    simp only [Category.assoc, ← G.map_comp, Iso.inv_hom_id_assoc,
      Iso.inv_hom_id, G.map_id, Category.id_comp, Category.comp_id]
  · exact (G.map_isZero (K.isZero_extend_X ComplexShape.embeddingUpNat i
      (fun n => by change (n : ℤ) ≠ i; omega))).eq_of_src _ _

/-- The original nonnegative homology reader after additive coefficient transport
and extension by zero. -/
def mapNonnegativeExtendHomologyIso (K : CochainComplex D ℕ) (n : ℕ) :
    ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (K.extend ComplexShape.embeddingUpNat)).homology (n : ℤ) ≅
      ((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj K).homology n :=
  (homologyFunctor E (ComplexShape.up ℤ) (n : ℤ)).mapIso
    (mapNonnegativeExtendIso G K) ≪≫
    ((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj K).extendHomologyIso
      ComplexShape.embeddingUpNat (by rfl)

/-- The coefficient and extension homology chart commutes with the original
cochain-map reader. -/
theorem mapNonnegativeExtendHomologyIso_hom_naturality
    {K L : CochainComplex D ℕ} (φ : K ⟶ L) (n : ℕ) :
    homologyMap ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map
        (extendMap φ ComplexShape.embeddingUpNat)) (n : ℤ) ≫
        (mapNonnegativeExtendHomologyIso G L n).hom =
      (mapNonnegativeExtendHomologyIso G K n).hom ≫
        homologyMap ((G.mapHomologicalComplex (ComplexShape.up ℕ)).map φ) n := by
  let H := homologyFunctor E (ComplexShape.up ℤ) (n : ℤ)
  have h₁ := congrArg H.map (mapNonnegativeExtendIso_hom_naturality G φ)
  simp only [H.map_comp] at h₁
  have h₂ := extendHomologyIso_hom_naturality
    ((G.mapHomologicalComplex (ComplexShape.up ℕ)).map φ)
    ComplexShape.embeddingUpNat (by rfl : ComplexShape.embeddingUpNat.f n = (n : ℤ))
  change H.map ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map
      (extendMap φ ComplexShape.embeddingUpNat)) ≫
      (H.map (mapNonnegativeExtendIso G L).hom ≫
        (((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj L).extendHomologyIso
          ComplexShape.embeddingUpNat (by rfl)).hom) =
    (H.map (mapNonnegativeExtendIso G K).hom ≫
      (((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj K).extendHomologyIso
        ComplexShape.embeddingUpNat (by rfl)).hom) ≫
      homologyMap ((G.mapHomologicalComplex (ComplexShape.up ℕ)).map φ) n
  rw [← Category.assoc, h₁, Category.assoc, h₂, Category.assoc]

/-- The inverse coefficient and extension chart preserves the original
nonnegative cochain-map reader. -/
theorem mapNonnegativeExtendHomologyIso_inv_naturality
    {K L : CochainComplex D ℕ} (φ : K ⟶ L) (n : ℕ) :
    homologyMap ((G.mapHomologicalComplex (ComplexShape.up ℕ)).map φ) n ≫
        (mapNonnegativeExtendHomologyIso G L n).inv =
      (mapNonnegativeExtendHomologyIso G K n).inv ≫
        homologyMap ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map
          (extendMap φ ComplexShape.embeddingUpNat)) (n : ℤ) := by
  calc
    _ = (mapNonnegativeExtendHomologyIso G K n).inv ≫
        ((mapNonnegativeExtendHomologyIso G K n).hom ≫
          homologyMap ((G.mapHomologicalComplex (ComplexShape.up ℕ)).map φ) n) ≫
        (mapNonnegativeExtendHomologyIso G L n).inv := by simp [Category.assoc]
    _ = (mapNonnegativeExtendHomologyIso G K n).inv ≫
        (homologyMap ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map
          (extendMap φ ComplexShape.embeddingUpNat)) (n : ℤ) ≫
          (mapNonnegativeExtendHomologyIso G L n).hom) ≫
        (mapNonnegativeExtendHomologyIso G L n).inv := by
      rw [← mapNonnegativeExtendHomologyIso_hom_naturality G φ n]
    _ = _ := by simp [Category.assoc]

end HomologicalComplex
