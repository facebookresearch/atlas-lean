/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.CochainComplex.HomotopyPushout.Basic
public import MathlibExt.Algebra.Homology.HomotopyCofiberSplitting

/-!
# Zero-source spans and the native cylinder

A span with zero source has homotopy pushout canonically isomorphic to its
target biproduct. The span with both legs equal to the identity is exactly
the native cylinder, with its existing contraction and endpoint homotopy.
These specializations retain the canonical cofiber and cylinder owners.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace CochainComplex.HomotopyPushout

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C]
variable {X Y Z : CochainComplex C ℤ} (f : X ⟶ Y) (g : X ⟶ Z)

/-- The zero-source comparison uses the existing canonical splitting. -/
def zeroSourceIso (hX : IsZero X) : obj f g ≅ Y ⊞ Z :=
  HomologicalComplex.homotopyCofiber.zeroSourceIso (signedSpanMap f g) hX

@[reassoc (attr := simp)]
theorem left_zeroSourceIso_hom (hX : IsZero X) :
    left f g ≫ (zeroSourceIso f g hX).hom = biprod.inl := by
  simp [left, zeroSourceIso, Category.assoc]

@[reassoc (attr := simp)]
theorem right_zeroSourceIso_hom (hX : IsZero X) :
    right f g ≫ (zeroSourceIso f g hX).hom = biprod.inr := by
  simp [right, zeroSourceIso, Category.assoc]

variable (X)

/-- The identity span is the native cylinder as an actual complex. -/
theorem identity_span_eq_cylinder : obj (𝟙 X) (𝟙 X) = X.cylinder := rfl

@[simp]
theorem identity_span_left : left (𝟙 X) (𝟙 X) =
    HomologicalComplex.cylinder.ι₀ X := rfl

@[simp]
theorem identity_span_right : right (𝟙 X) (𝟙 X) =
    HomologicalComplex.cylinder.ι₁ X := rfl

/-- The identity-span homotopy pushout contracts by the native cylinder equivalence. -/
def cylinderHomotopyEquiv : HomotopyEquiv (obj (𝟙 X) (𝟙 X)) X :=
  HomologicalComplex.cylinder.homotopyEquiv X (fun j : ℤ => ⟨j - 1, by simp⟩)

/-- Its two endpoint maps are related by the native cylinder homotopy. -/
def cylinderEndpointHomotopy : Homotopy (left (𝟙 X) (𝟙 X)) (right (𝟙 X) (𝟙 X)) :=
  HomologicalComplex.cylinder.homotopy₀₁ X (fun j : ℤ => ⟨j - 1, by simp⟩)

@[simp]
theorem cylinderHomotopyEquiv_inv :
    (cylinderHomotopyEquiv X).inv = left (𝟙 X) (𝟙 X) := rfl

@[reassoc (attr := simp)]
theorem left_cylinderHomotopyEquiv_hom :
    left (𝟙 X) (𝟙 X) ≫ (cylinderHomotopyEquiv X).hom = 𝟙 X :=
  HomologicalComplex.cylinder.ι₀_π X

@[reassoc (attr := simp)]
theorem right_cylinderHomotopyEquiv_hom :
    right (𝟙 X) (𝟙 X) ≫ (cylinderHomotopyEquiv X).hom = 𝟙 X :=
  HomologicalComplex.cylinder.ι₁_π X

end CochainComplex.HomotopyPushout
