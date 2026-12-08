/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.Embedding.ExtendCompositionCoherence
public import MathlibExt.Algebra.Homology.HomotopyCofiberFunctor.Extend

/-!
# Composition coherence of canonical cofiber extension

The native comparison from successive extensions to extension along the
composite embedding induces an actual arrow isomorphism. Applying the
arbitrary-shape cofiber functor and then its canonical extension comparison
agrees with the two successive canonical cofiber comparisons and the
native comparison on the original cofiber. The image is incoming-closed
through both embeddings; no predecessor hypothesis is used.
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
  {F G : HomologicalComplex C c₀} (φ : F ⟶ G)

/-- The original native extension comparisons on the source and target
form the actual arrow isomorphism for composite extension. -/
def extendCompArrowIso :
    Arrow.mk (HomologicalComplex.extendMap (HomologicalComplex.extendMap φ e₁) e₂) ≅
      Arrow.mk (HomologicalComplex.extendMap φ (e₁.comp e₂)) :=
  Arrow.isoOfNatIso (e₁.extendFunctorCompIso (C := C) e₂) (Arrow.mk φ)

section OneEmbedding

variable [e₁.IsTruncLE]

@[reassoc]
private theorem inlX_extendIso_inv_f_comp (i j : I₀) (hji : c₀.Rel j i) :
    inlX φ i j hji ≫ ((homotopyCofiber φ).extendXIso e₁ rfl).inv ≫
        (extendIso φ e₁).inv.f (e₁.f j) =
      (F.extendXIso e₁ rfl).inv ≫
        inlX (HomologicalComplex.extendMap φ e₁) (e₁.f i) (e₁.f j) (e₁.rel hji) := by
  apply (cancel_mono ((extendIso φ e₁).hom.f (e₁.f j))).1
  simp only [Category.assoc]
  rw [inlX_extendIso_hom_f φ e₁ i j hji]
  simp [Category.assoc, ← HomologicalComplex.comp_f]

@[reassoc]
private theorem inrX_extendIso_inv_f_comp (i : I₀) :
    inrX φ i ≫ ((homotopyCofiber φ).extendXIso e₁ rfl).inv ≫
        (extendIso φ e₁).inv.f (e₁.f i) =
      (G.extendXIso e₁ rfl).inv ≫ inrX (HomologicalComplex.extendMap φ e₁) (e₁.f i) := by
  have hh := HomologicalComplex.congr_hom (inr_extendIso_hom φ e₁) (e₁.f i)
  change inrX (HomologicalComplex.extendMap φ e₁) (e₁.f i) ≫
      (extendIso φ e₁).hom.f (e₁.f i) =
    (HomologicalComplex.extendMap (inr φ) e₁).f (e₁.f i) at hh
  rw [HomologicalComplex.extendMap_f (inr φ) e₁ rfl] at hh
  apply (cancel_mono ((extendIso φ e₁).hom.f (e₁.f i))).1
  simp only [Category.assoc]
  rw [hh]
  simp [Category.assoc, ← HomologicalComplex.comp_f]

end OneEmbedding

variable [e₁.IsTruncLE] [e₂.IsTruncLE]

@[reassoc]
private theorem inlX_iteratedExtendIso_inv_f (i j : I₀) (hji : c₀.Rel j i) :
    inlX φ i j hji ≫
        (HomologicalComplex.extendCompSourceXIso (homotopyCofiber φ) e₁ e₂ j
          (e₂.f (e₁.f j)) rfl).inv ≫
        (HomologicalComplex.extendMap (extendIso φ e₁).inv e₂).f (e₂.f (e₁.f j)) ≫
        (extendIso (HomologicalComplex.extendMap φ e₁) e₂).inv.f (e₂.f (e₁.f j)) =
      (HomologicalComplex.extendCompSourceXIso F e₁ e₂ i
        (e₂.f (e₁.f i)) rfl).inv ≫
        inlX (HomologicalComplex.extendMap (HomologicalComplex.extendMap φ e₁) e₂)
          (e₂.f (e₁.f i)) (e₂.f (e₁.f j)) (e₂.rel (e₁.rel hji)) := by
  simp only [HomologicalComplex.extendCompSourceXIso, Iso.trans_inv, Category.assoc]
  rw [HomologicalComplex.extendMap_f _ e₂ rfl]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [inlX_extendIso_inv_f_comp_assoc e₁ φ i j hji,
    inlX_extendIso_inv_f_comp e₂ (HomologicalComplex.extendMap φ e₁)
      (e₁.f i) (e₁.f j) (e₁.rel hji)]

@[reassoc]
private theorem inrX_iteratedExtendIso_inv_f (i : I₀) :
    inrX φ i ≫
        (HomologicalComplex.extendCompSourceXIso (homotopyCofiber φ) e₁ e₂ i
          (e₂.f (e₁.f i)) rfl).inv ≫
        (HomologicalComplex.extendMap (extendIso φ e₁).inv e₂).f (e₂.f (e₁.f i)) ≫
        (extendIso (HomologicalComplex.extendMap φ e₁) e₂).inv.f (e₂.f (e₁.f i)) =
      (HomologicalComplex.extendCompSourceXIso G e₁ e₂ i
        (e₂.f (e₁.f i)) rfl).inv ≫
        inrX (HomologicalComplex.extendMap (HomologicalComplex.extendMap φ e₁) e₂)
          (e₂.f (e₁.f i)) := by
  simp only [HomologicalComplex.extendCompSourceXIso, Iso.trans_inv, Category.assoc]
  rw [HomologicalComplex.extendMap_f _ e₂ rfl]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [inrX_extendIso_inv_f_comp_assoc e₁ φ i,
    inrX_extendIso_inv_f_comp e₂ (HomologicalComplex.extendMap φ e₁) (e₁.f i)]

/-- The direct canonical cofiber extension comparison agrees with the
successive canonical comparisons through the actual native composite-extension
arrow isomorphism. Initial and isolated source indices are included. -/
@[reassoc]
theorem extendIso_comp_anyShape :
    mapArrowHomAnyShape (extendCompArrowIso e₁ e₂ φ).hom ≫
        (extendIso φ (e₁.comp e₂)).hom =
      (extendIso (HomologicalComplex.extendMap φ e₁) e₂).hom ≫
        HomologicalComplex.extendMap (extendIso φ e₁).hom e₂ ≫
        (HomologicalComplex.extendCompIso (homotopyCofiber φ) e₁ e₂).hom := by
  let a := (extendCompArrowIso e₁ e₂ φ).hom
  let θ₁ := extendIso φ e₁
  let θ₂ := extendIso (HomologicalComplex.extendMap φ e₁) e₂
  let θ₁₂ := extendIso φ (e₁.comp e₂)
  let μ := HomologicalComplex.extendCompIso (homotopyCofiber φ) e₁ e₂
  let β := (e₂.extendFunctor C).mapIso θ₁
  have hcancel : HomologicalComplex.extendMap θ₁.inv e₂ ≫ θ₂.inv ≫
      (θ₂.hom ≫ HomologicalComplex.extendMap θ₁.hom e₂ ≫ μ.hom) = μ.hom := by
    simp [Category.assoc, ← HomologicalComplex.extendMap_comp]
  have h : HomologicalComplex.extendMap θ₁.inv e₂ ≫ θ₂.inv ≫
      mapArrowHomAnyShape a ≫ θ₁₂.hom = μ.hom := by
    ext i₂
    by_cases hi : ∃ i₀, e₂.f (e₁.f i₀) = i₂
    · obtain ⟨i₀, rfl⟩ := hi
      apply (cancel_epi (HomologicalComplex.extendCompSourceXIso
        (homotopyCofiber φ) e₁ e₂ i₀ (e₂.f (e₁.f i₀)) rfl).inv).1
      change (HomologicalComplex.extendCompSourceXIso
          (homotopyCofiber φ) e₁ e₂ i₀ (e₂.f (e₁.f i₀)) rfl).inv ≫
          (HomologicalComplex.extendMap θ₁.inv e₂).f (e₂.f (e₁.f i₀)) ≫
          θ₂.inv.f (e₂.f (e₁.f i₀)) ≫
          (mapArrowHomAnyShape a).f (e₂.f (e₁.f i₀)) ≫
          θ₁₂.hom.f (e₂.f (e₁.f i₀)) =
        (HomologicalComplex.extendCompSourceXIso
          (homotopyCofiber φ) e₁ e₂ i₀ (e₂.f (e₁.f i₀)) rfl).inv ≫
          μ.hom.f (e₂.f (e₁.f i₀))
      have hμ : μ.hom.f (e₂.f (e₁.f i₀)) =
          (HomologicalComplex.extendCompSourceXIso (homotopyCofiber φ)
            e₁ e₂ i₀ (e₂.f (e₁.f i₀)) rfl).hom ≫
            ((homotopyCofiber φ).extendXIso (e₁.comp e₂) rfl).inv :=
        HomologicalComplex.extendCompIsoOfEq_hom_f (homotopyCofiber φ)
          e₁ e₂ (e₁.comp e₂) (fun _ => rfl) i₀ (e₂.f (e₁.f i₀)) rfl
      rw [hμ]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      have hinr : inrX (HomologicalComplex.extendMap φ (e₁.comp e₂))
          (e₂.f (e₁.f i₀)) ≫ θ₁₂.hom.f (e₂.f (e₁.f i₀)) =
          (G.extendXIso (e₁.comp e₂) rfl).hom ≫ inrX φ i₀ ≫
            ((homotopyCofiber φ).extendXIso (e₁.comp e₂) rfl).inv :=
        inrX_extendComponentIso_hom φ (e₁.comp e₂) i₀
      have hG : a.right.f (e₂.f (e₁.f i₀)) =
          (HomologicalComplex.extendCompSourceXIso G e₁ e₂ i₀
            (e₂.f (e₁.f i₀)) rfl).hom ≫
            (G.extendXIso (e₁.comp e₂) rfl).inv :=
        HomologicalComplex.extendCompIsoOfEq_hom_f G e₁ e₂ (e₁.comp e₂)
          (fun _ => rfl) i₀ (e₂.f (e₁.f i₀)) rfl
      by_cases hn : c₀.Rel i₀ (c₀.next i₀)
      · apply ext_from_X φ (c₀.next i₀) i₀ hn
        · rw [inlX_iteratedExtendIso_inv_f_assoc e₁ e₂ φ (c₀.next i₀) i₀ hn,
            inlX_mapArrowHomAnyShape_assoc a (e₂.f (e₁.f (c₀.next i₀)))
              (e₂.f (e₁.f i₀)) (e₂.rel (e₁.rel hn))]
          have hF : a.left.f (e₂.f (e₁.f (c₀.next i₀))) =
              (HomologicalComplex.extendCompSourceXIso F e₁ e₂ (c₀.next i₀)
                (e₂.f (e₁.f (c₀.next i₀))) rfl).hom ≫
                (F.extendXIso (e₁.comp e₂) rfl).inv :=
            HomologicalComplex.extendCompIsoOfEq_hom_f F e₁ e₂ (e₁.comp e₂)
              (fun _ => rfl) (c₀.next i₀) (e₂.f (e₁.f (c₀.next i₀))) rfl
          rw [hF, inlX_extendIso_hom_f φ (e₁.comp e₂) (c₀.next i₀) i₀ hn]
          simp only [Category.assoc, Iso.inv_hom_id_assoc]
        · rw [inrX_iteratedExtendIso_inv_f_assoc e₁ e₂ φ i₀,
            inrX_mapArrowHomAnyShape_assoc a (e₂.f (e₁.f i₀)), hG, hinr]
          simp only [Category.assoc, Iso.inv_hom_id_assoc]
      · apply ext_from_X' φ i₀ hn
        rw [inrX_iteratedExtendIso_inv_f_assoc e₁ e₂ φ i₀,
          inrX_mapArrowHomAnyShape_assoc a (e₂.f (e₁.f i₀)), hG, hinr]
        simp only [Category.assoc, Iso.inv_hom_id_assoc]
    · exact (HomologicalComplex.isZero_extendExtend_X_of_notMem (homotopyCofiber φ)
        e₁ e₂ i₂ (by simpa only [not_exists] using hi)).eq_of_src _ _
  apply (cancel_epi (β.inv ≫ θ₂.inv)).1
  simpa only [Category.assoc] using h.trans hcancel.symm

end HomologicalComplex.homotopyCofiber
