/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.CochainComplex.HomotopyPushout.Basic
public import MathlibExt.Algebra.Homology.HomotopyCofiberMappingCone

/-!
# Symmetry of the signed-span homotopy pushout

Swapping the targets of the span also negates its source. The native arrow
isomorphism therefore induces a cone isomorphism whose target restrictions
are exchanged and whose shifted-source component is negative. This is the
sign required by the two signed-span triangles.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace CochainComplex.HomotopyPushout

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C]
variable {X Y Z : CochainComplex C ℤ} (f : X ⟶ Y) (g : X ⟶ Z)

private def negIdentityIso (X : CochainComplex C ℤ) : X ≅ X where
  hom := -𝟙 X
  inv := -𝟙 X
  hom_inv_id := by simp
  inv_hom_id := by simp

/-- The target swap together with source negation is an isomorphism of arrows. -/
def swapArrowIso : Arrow.mk (signedSpanMap f g) ≅ Arrow.mk (signedSpanMap g f) :=
  Arrow.isoMk (negIdentityIso X) (biprod.braiding Y Z) (by
    apply biprod.hom_ext
    · simp [negIdentityIso, signedSpanMap, biprod.braiding, Category.assoc]
    · simp [negIdentityIso, signedSpanMap, biprod.braiding, Category.assoc])

/-- The symmetry is the existing native cofiber map of that arrow isomorphism. -/
def swapIso : obj f g ≅ obj g f :=
  HomologicalComplex.homotopyCofiber.mapArrowIso
    (signedSpanMap f g) (signedSpanMap g f)
    (fun j : ℤ => ⟨j - 1, by simp⟩) (swapArrowIso f g)

@[reassoc]
theorem inr_swapIso_hom :
    mappingCone.inr (signedSpanMap f g) ≫ (swapIso f g).hom =
      (biprod.braiding Y Z).hom ≫ mappingCone.inr (signedSpanMap g f) := by
  exact HomologicalComplex.homotopyCofiber.inr_mapArrowHom
    (fun j : ℤ => ⟨j - 1, by simp⟩) (swapArrowIso f g).hom

@[reassoc (attr := simp)]
theorem left_swapIso_hom : left f g ≫ (swapIso f g).hom = right g f := by
  rw [left, Category.assoc, inr_swapIso_hom]
  simp [right, biprod.braiding, biprod.lift_eq, Category.assoc]

@[reassoc (attr := simp)]
theorem right_swapIso_hom : right f g ≫ (swapIso f g).hom = left g f := by
  rw [right, Category.assoc, inr_swapIso_hom]
  simp [left, biprod.braiding, biprod.lift_eq, Category.assoc]

/-- The shifted-source summand changes sign under the target swap. -/
@[reassoc]
theorem inl_swapIso_hom_f (n : ℤ) :
    (mappingCone.inl (signedSpanMap f g)).v (n + 1) n (by omega) ≫
      (swapIso f g).hom.f n =
        -(mappingCone.inl (signedSpanMap g f)).v (n + 1) n (by omega) := by
  simpa [swapIso, swapArrowIso, negIdentityIso, mappingCone.inl,
    Preadditive.neg_comp] using
    HomologicalComplex.homotopyCofiber.inlX_mapArrowHom
      (fun j : ℤ => ⟨j - 1, by simp⟩) (swapArrowIso f g).hom (n + 1) n rfl

/-- Swapping a span twice recovers the original cone map. -/
@[reassoc (attr := simp)]
theorem swapIso_hom_comp_swapIso_hom :
    (swapIso f g).hom ≫ (swapIso g f).hom = 𝟙 (obj f g) := by
  have h : (swapArrowIso g f).hom = (swapArrowIso f g).inv := by
    ext <;> rfl
  change HomologicalComplex.homotopyCofiber.mapArrowHom _ _ _ (swapArrowIso f g).hom ≫
    HomologicalComplex.homotopyCofiber.mapArrowHom _ _ _ (swapArrowIso g f).hom = _
  rw [h, ← HomologicalComplex.homotopyCofiber.mapArrowHom_comp,
    Iso.hom_inv_id, HomologicalComplex.homotopyCofiber.mapArrowHom_id]

end CochainComplex.HomotopyPushout
