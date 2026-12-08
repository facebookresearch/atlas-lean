/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomotopyCofiberFunctor.Extend

/-!
# Extension of homotopies on native cofiber maps

Native Homotopy.extend transports a map homotopy to the extensions of
its complexes. The canonical incoming-closed cofiber comparison then
transports its source to the cofiber of the extended arrow. Both native
source and target components are retained on the represented indices.
The transport preserves composition and reversal of map homotopies.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v w w'

namespace HomologicalComplex.homotopyCofiber

variable {C : Type u} [Category.{v} C] [Preadditive C]
  [HasZeroObject C] [HasBinaryBiproducts C]
  {ι : Type w} {ι' : Type w'} {c : ComplexShape ι} {c' : ComplexShape ι'}
  [DecidableRel c.Rel] [DecidableRel c'.Rel]
  (e : c.Embedding c') [e.IsTruncLE]
  {F G K : HomologicalComplex C c} (φ : F ⟶ G)

/-- Transport an actual cofiber map through the canonical extension comparison. -/
def extendCofiberMap (f : homotopyCofiber φ ⟶ K) :
    homotopyCofiber (HomologicalComplex.extendMap φ e) ⟶ K.extend e :=
  (extendIso φ e).hom ≫ HomologicalComplex.extendMap f e

/-- Transport native Homotopy.extend through the same canonical cofiber object comparison. -/
def extendCofiberMapHomotopy {f₁ f₂ : homotopyCofiber φ ⟶ K} (h : Homotopy f₁ f₂) :
    Homotopy (extendCofiberMap e φ f₁) (extendCofiberMap e φ f₂) :=
  (h.extend e).compLeft (extendIso φ e).hom

/-- The homotopy transport reads the native extended component through
the canonical cofiber extension isomorphism. -/
theorem extendCofiberMapHomotopy_hom {f₁ f₂ : homotopyCofiber φ ⟶ K}
    (h : Homotopy f₁ f₂) (i j : ι) :
    (extendCofiberMapHomotopy e φ h).hom (e.f i) (e.f j) =
      (extendIso φ e).hom.f (e.f i) ≫
        ((homotopyCofiber φ).extendXIso e rfl).hom ≫ h.hom i j ≫
          (K.extendXIso e rfl).inv := by
  simp [extendCofiberMapHomotopy, Homotopy.extend_hom_eq, Category.assoc]

/-- The native target inclusion transports the original target component of the map homotopy. -/
@[reassoc]
theorem inrX_extendCofiberMapHomotopy_hom {f₁ f₂ : homotopyCofiber φ ⟶ K}
    (h : Homotopy f₁ f₂) (i j : ι) :
    inrX (HomologicalComplex.extendMap φ e) (e.f i) ≫
      (extendCofiberMapHomotopy e φ h).hom (e.f i) (e.f j) =
        (G.extendXIso e rfl).hom ≫ inrX φ i ≫ h.hom i j ≫
          (K.extendXIso e rfl).inv := by
  rw [extendCofiberMapHomotopy_hom]
  have hh := HomologicalComplex.congr_hom (inr_extendIso_hom φ e) (e.f i)
  change inrX (HomologicalComplex.extendMap φ e) (e.f i) ≫
      (extendIso φ e).hom.f (e.f i) =
        (HomologicalComplex.extendMap (inr φ) e).f (e.f i) at hh
  rw [← Category.assoc, ← Category.assoc, ← Category.assoc, hh,
    HomologicalComplex.extendMap_f (inr φ) e rfl]
  simp [Category.assoc]

/-- The shifted-source component retains its original coefficient through
the actual native extension charts. -/
@[reassoc]
theorem inlX_extendCofiberMapHomotopy_hom {f₁ f₂ : homotopyCofiber φ ⟶ K}
    (h : Homotopy f₁ f₂) (i j k : ι) (hji : c.Rel j i) :
    inlX (HomologicalComplex.extendMap φ e) (e.f i) (e.f j) (e.rel hji) ≫
      (extendCofiberMapHomotopy e φ h).hom (e.f j) (e.f k) =
        (F.extendXIso e rfl).hom ≫ inlX φ i j hji ≫ h.hom j k ≫
          (K.extendXIso e rfl).inv := by
  rw [extendCofiberMapHomotopy_hom]
  simp only [Category.assoc]
  rw [inlX_extendIso_hom_f_assoc φ e i j hji]
  simp [Category.assoc]

/-- Extension transport preserves native composition of map homotopies. -/
theorem extendCofiberMapHomotopy_trans {f₁ f₂ f₃ : homotopyCofiber φ ⟶ K}
    (h₁ : Homotopy f₁ f₂) (h₂ : Homotopy f₂ f₃) :
    extendCofiberMapHomotopy e φ (h₁.trans h₂) =
      (extendCofiberMapHomotopy e φ h₁).trans (extendCofiberMapHomotopy e φ h₂) := by
  ext i' j'
  by_cases hi' : ∃ i, e.f i = i'
  · obtain ⟨i, rfl⟩ := hi'
    by_cases hj' : ∃ j, e.f j = j'
    · obtain ⟨j, rfl⟩ := hj'
      simp [extendCofiberMapHomotopy_hom, Homotopy.trans_hom,
        Preadditive.comp_add, Preadditive.add_comp]
    · exact (K.isZero_extend_X e j' (by simpa only [not_exists] using hj')).eq_of_tgt _ _
  · have hz : IsZero ((homotopyCofiber (HomologicalComplex.extendMap φ e)).X i') :=
      IsZero.of_iso ((homotopyCofiber φ).isZero_extend_X e i'
        (by simpa only [not_exists] using hi'))
        ((HomologicalComplex.eval C c' i').mapIso (extendIso φ e))
    exact hz.eq_of_src _ _

/-- Extension transport preserves native reversal of map homotopies. -/
theorem extendCofiberMapHomotopy_symm {f₁ f₂ : homotopyCofiber φ ⟶ K}
    (h : Homotopy f₁ f₂) :
    extendCofiberMapHomotopy e φ h.symm = (extendCofiberMapHomotopy e φ h).symm := by
  ext i' j'
  by_cases hi' : ∃ i, e.f i = i'
  · obtain ⟨i, rfl⟩ := hi'
    by_cases hj' : ∃ j, e.f j = j'
    · obtain ⟨j, rfl⟩ := hj'
      simp [extendCofiberMapHomotopy_hom, Homotopy.symm_hom,
        Preadditive.comp_neg, Preadditive.neg_comp]
    · exact (K.isZero_extend_X e j' (by simpa only [not_exists] using hj')).eq_of_tgt _ _
  · have hz : IsZero ((homotopyCofiber (HomologicalComplex.extendMap φ e)).X i') :=
      IsZero.of_iso ((homotopyCofiber φ).isZero_extend_X e i'
        (by simpa only [not_exists] using hi'))
        ((HomologicalComplex.eval C c' i').mapIso (extendIso φ e))
    exact hz.eq_of_src _ _

end HomologicalComplex.homotopyCofiber
