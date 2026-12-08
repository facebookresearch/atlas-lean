/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomotopyCofiberFunctor.Restriction
public import MathlibExt.Algebra.Homology.Embedding.RestrictionHomotopyClosed

/-!
# Closed-image restriction of cofiber-map homotopies

The restricted native map homotopy is transported through the SAME
canonical cofiber restriction isomorphism. Outgoing closure provides
the object comparison and incoming closure preserves the homotopy.
The resulting source and target components are the original image
components through the native restriction charts.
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
  (e : c.Embedding c') [e.IsTruncGE] [e.IsTruncLE]
  {F G K : HomologicalComplex C c'} (φ : F ⟶ G)

/-- Transport a restricted actual cofiber map through the original comparison. -/
def restrictCofiberMap (f : homotopyCofiber φ ⟶ K) :
    homotopyCofiber (HomologicalComplex.restrictionMap φ e) ⟶ K.restriction e :=
  (restrictionIso φ e).inv ≫ HomologicalComplex.restrictionMap f e

/-- Restrict an actual map homotopy and transport its source by the same object isomorphism. -/
def restrictCofiberMapHomotopy {f₁ f₂ : homotopyCofiber φ ⟶ K} (h : Homotopy f₁ f₂) :
    Homotopy (restrictCofiberMap e φ f₁) (restrictCofiberMap e φ f₂) :=
  (Homotopy.restrictClosed e h).compLeft (restrictionIso φ e).inv

theorem restrictCofiberMapHomotopy_hom {f₁ f₂ : homotopyCofiber φ ⟶ K}
    (h : Homotopy f₁ f₂) (i j : ι) :
    (restrictCofiberMapHomotopy e φ h).hom i j =
      (restrictionIso φ e).inv.f i ≫ h.hom (e.f i) (e.f j) := rfl

/-- The transported source component retains the actual native restriction chart. -/
@[reassoc]
theorem inlX_restrictCofiberMapHomotopy_hom {f₁ f₂ : homotopyCofiber φ ⟶ K}
    (h : Homotopy f₁ f₂) (k i j : ι) (hik : c.Rel i k) :
    (F.restrictionXIso e rfl).inv ≫
      inlX (HomologicalComplex.restrictionMap φ e) k i hik ≫
      (restrictCofiberMapHomotopy e φ h).hom i j =
        inlX φ (e.f k) (e.f i) (e.rel hik) ≫
          ((homotopyCofiber φ).restrictionXIso e rfl).inv ≫
            h.hom (e.f i) (e.f j) := by
  rw [restrictCofiberMapHomotopy_hom]
  have hs : (F.restrictionXIso e rfl).inv ≫
      inlX (HomologicalComplex.restrictionMap φ e) k i hik ≫
      (restrictionIso φ e).inv.f i =
      inlX φ (e.f k) (e.f i) (e.rel hik) ≫
        ((homotopyCofiber φ).restrictionXIso e rfl).inv := by
    apply (cancel_mono ((restrictionIso φ e).hom.f i)).1
    simp only [Category.assoc]
    rw [inlX_restrictionIso_hom_f φ e k i hik]
    simp [Category.assoc, ← HomologicalComplex.comp_f]
  simpa only [Category.assoc] using congrArg (fun f => f ≫ h.hom (e.f i) (e.f j)) hs

/-- The target component is the image component through the native target chart. -/
@[reassoc]
theorem inrX_restrictCofiberMapHomotopy_hom {f₁ f₂ : homotopyCofiber φ ⟶ K}
    (h : Homotopy f₁ f₂) (i j : ι) :
    (G.restrictionXIso e rfl).inv ≫
      inrX (HomologicalComplex.restrictionMap φ e) i ≫
      (restrictCofiberMapHomotopy e φ h).hom i j =
        inrX φ (e.f i) ≫ ((homotopyCofiber φ).restrictionXIso e rfl).inv ≫
          h.hom (e.f i) (e.f j) := by
  rw [restrictCofiberMapHomotopy_hom]
  have hs : (G.restrictionXIso e rfl).inv ≫
      inrX (HomologicalComplex.restrictionMap φ e) i ≫
      (restrictionIso φ e).inv.f i =
      inrX φ (e.f i) ≫ ((homotopyCofiber φ).restrictionXIso e rfl).inv := by
    apply (cancel_mono ((restrictionIso φ e).hom.f i)).1
    simp only [Category.assoc]
    rw [inrX_restrictionIso_hom_f φ e i]
    simp [Category.assoc, ← HomologicalComplex.comp_f]
  simpa only [Category.assoc] using congrArg (fun f => f ≫ h.hom (e.f i) (e.f j)) hs

theorem restrictCofiberMapHomotopy_trans {f₁ f₂ f₃ : homotopyCofiber φ ⟶ K}
    (h₁ : Homotopy f₁ f₂) (h₂ : Homotopy f₂ f₃) :
    restrictCofiberMapHomotopy e φ (h₁.trans h₂) =
      (restrictCofiberMapHomotopy e φ h₁).trans (restrictCofiberMapHomotopy e φ h₂) := by
  ext i j
  simp [restrictCofiberMapHomotopy_hom, Homotopy.trans_hom, Preadditive.comp_add]

theorem restrictCofiberMapHomotopy_symm {f₁ f₂ : homotopyCofiber φ ⟶ K}
    (h : Homotopy f₁ f₂) :
    restrictCofiberMapHomotopy e φ h.symm = (restrictCofiberMapHomotopy e φ h).symm := by
  ext i j
  simp [restrictCofiberMapHomotopy_hom, Homotopy.symm_hom, Preadditive.comp_neg]

end HomologicalComplex.homotopyCofiber
