/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.Embedding.RestrictionComposition
public import MathlibExt.Algebra.Homology.HomotopyCofiberFunctor.RestrictionMapHomotopy

/-!
# Composition coherence of canonical cofiber restriction

The direct comparison for restriction along a composite embedding agrees
with the two successive canonical comparisons. Outgoing closure is enough
for the object comparison. The existing closed-image map and homotopy
transport agree when both images are also incoming-closed. Neither shape
needs a predecessor at every index.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v w₀ w₁ w₂

namespace HomologicalComplex.homotopyCofiber

variable {C : Type u} [Category.{v} C] [Preadditive C]
  [HasZeroObject C] [HasBinaryBiproducts C]
  {I₀ : Type w₀} {I₁ : Type w₁} {I₂ : Type w₂}
  {c₀ : ComplexShape I₀} {c₁ : ComplexShape I₁} {c₂ : ComplexShape I₂}
  [DecidableRel c₀.Rel] [DecidableRel c₁.Rel] [DecidableRel c₂.Rel]
  (e₁ : c₀.Embedding c₁) (e₂ : c₁.Embedding c₂)
  [e₁.IsTruncGE] [e₂.IsTruncGE]
  {F G : HomologicalComplex C c₂} (φ : F ⟶ G)

/-- The direct outgoing-closed cofiber restriction comparison is exactly
the successive native comparisons along both embeddings. -/
@[reassoc]
theorem restrictionIso_comp_anyShape :
    (restrictionIso φ (e₁.comp e₂)).hom =
      HomologicalComplex.restrictionMap (restrictionIso φ e₂).hom e₁ ≫
        (restrictionIso (HomologicalComplex.restrictionMap φ e₂) e₁).hom := by
  ext i
  by_cases hi : c₀.Rel i (c₀.next i)
  · apply ext_to_X (HomologicalComplex.restrictionMap φ (e₁.comp e₂)) i (c₀.next i) hi
    · change (restrictionComponentIso φ (e₁.comp e₂) i).hom ≫
          fstX (HomologicalComplex.restrictionMap φ (e₁.comp e₂)) i (c₀.next i) hi =
        (restrictionComponentIso φ e₂ (e₁.f i)).hom ≫
          (restrictionComponentIso (HomologicalComplex.restrictionMap φ e₂) e₁ i).hom ≫
          fstX (HomologicalComplex.restrictionMap φ (e₁.comp e₂)) i (c₀.next i) hi
      rw [restrictionComponentIso_hom_fstX φ (e₁.comp e₂) i (c₀.next i) hi,
        restrictionComponentIso_hom_fstX (HomologicalComplex.restrictionMap φ e₂)
          e₁ i (c₀.next i) hi]
      simp only [HomologicalComplex.restrictionXIso_rfl, Iso.refl_hom, Category.id_comp]
      rw [restrictionComponentIso_hom_fstX φ e₂ (e₁.f i) (e₁.f (c₀.next i)) (e₁.rel hi)]
      simp only [HomologicalComplex.restrictionXIso_rfl, Iso.refl_hom, Category.id_comp]
    · change (restrictionComponentIso φ (e₁.comp e₂) i).hom ≫
          sndX (HomologicalComplex.restrictionMap φ (e₁.comp e₂)) i =
        (restrictionComponentIso φ e₂ (e₁.f i)).hom ≫
          (restrictionComponentIso (HomologicalComplex.restrictionMap φ e₂) e₁ i).hom ≫
          sndX (HomologicalComplex.restrictionMap φ (e₁.comp e₂)) i
      rw [restrictionComponentIso_hom_sndX φ (e₁.comp e₂) i,
        restrictionComponentIso_hom_sndX (HomologicalComplex.restrictionMap φ e₂) e₁ i]
      simp only [HomologicalComplex.restrictionXIso_rfl, Iso.refl_hom, Category.id_comp]
      rw [restrictionComponentIso_hom_sndX φ e₂ (e₁.f i)]
      simp only [HomologicalComplex.restrictionXIso_rfl, Iso.refl_hom, Category.id_comp]
  · apply ext_to_X' (HomologicalComplex.restrictionMap φ (e₁.comp e₂)) i hi
    change (restrictionComponentIso φ (e₁.comp e₂) i).hom ≫
        sndX (HomologicalComplex.restrictionMap φ (e₁.comp e₂)) i =
      (restrictionComponentIso φ e₂ (e₁.f i)).hom ≫
        (restrictionComponentIso (HomologicalComplex.restrictionMap φ e₂) e₁ i).hom ≫
        sndX (HomologicalComplex.restrictionMap φ (e₁.comp e₂)) i
    rw [restrictionComponentIso_hom_sndX φ (e₁.comp e₂) i,
      restrictionComponentIso_hom_sndX (HomologicalComplex.restrictionMap φ e₂) e₁ i]
    simp only [HomologicalComplex.restrictionXIso_rfl, Iso.refl_hom, Category.id_comp]
    rw [restrictionComponentIso_hom_sndX φ e₂ (e₁.f i)]
    simp only [HomologicalComplex.restrictionXIso_rfl, Iso.refl_hom, Category.id_comp]

section Homotopy

variable [e₁.IsTruncLE] [e₂.IsTruncLE]

/-- The actual map out of the native cofiber restricts coherently through
the two canonical object comparisons. -/
theorem restrictCofiberMap_comp {K : HomologicalComplex C c₂}
    (f : homotopyCofiber φ ⟶ K) :
    restrictCofiberMap (e₁.comp e₂) φ f =
      restrictCofiberMap e₁ (HomologicalComplex.restrictionMap φ e₂)
        (restrictCofiberMap e₂ φ f) := by
  apply (cancel_epi (restrictionIso φ (e₁.comp e₂)).hom).1
  dsimp only [restrictCofiberMap]
  simp only [Iso.hom_inv_id_assoc]
  rw [restrictionIso_comp_anyShape e₁ e₂ φ]
  simp [Category.assoc, ← HomologicalComplex.restrictionMap_comp,
    HomologicalComplex.restrictionMap_comp_embedding]

/-- The two restrictions of an actual map homotopy have the same native
components as its direct restriction along the composite embedding. -/
theorem restrictCofiberMapHomotopy_comp_hom {K : HomologicalComplex C c₂}
    {f g : homotopyCofiber φ ⟶ K} (h : Homotopy f g) (i j : I₀) :
    (restrictCofiberMapHomotopy (e₁.comp e₂) φ h).hom i j =
      (restrictCofiberMapHomotopy e₁ (HomologicalComplex.restrictionMap φ e₂)
        (restrictCofiberMapHomotopy e₂ φ h)).hom i j := by
  have hθ : (restrictionIso φ (e₁.comp e₂)).inv =
      (restrictionIso (HomologicalComplex.restrictionMap φ e₂) e₁).inv ≫
        HomologicalComplex.restrictionMap (restrictionIso φ e₂).inv e₁ := by
    apply (cancel_epi (restrictionIso φ (e₁.comp e₂)).hom).1
    rw [Iso.hom_inv_id]
    rw [restrictionIso_comp_anyShape e₁ e₂ φ]
    simp [Category.assoc, ← HomologicalComplex.restrictionMap_comp]
  have hθi := HomologicalComplex.congr_hom hθ i
  change (restrictionIso φ (e₁.comp e₂)).inv.f i ≫
      h.hom (e₂.f (e₁.f i)) (e₂.f (e₁.f j)) =
    (restrictionIso (HomologicalComplex.restrictionMap φ e₂) e₁).inv.f i ≫
      (restrictionIso φ e₂).inv.f (e₁.f i) ≫
      h.hom (e₂.f (e₁.f i)) (e₂.f (e₁.f j))
  simpa only [HomologicalComplex.comp_f, HomologicalComplex.restrictionMap_f,
    Category.assoc] using congrArg
      (fun f => f ≫ h.hom (e₂.f (e₁.f i)) (e₂.f (e₁.f j))) hθi

end Homotopy

end HomologicalComplex.homotopyCofiber
