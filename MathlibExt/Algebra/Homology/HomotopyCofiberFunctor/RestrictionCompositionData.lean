/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomotopyCofiberFunctor.RestrictionComposition
public import MathlibExt.Algebra.Homology.HomotopyCofiberFunctor.RestrictionDesc
public import MathlibExt.Algebra.Homology.HomotopyCofiberFunctor.RestrictionHomotopySquare

/-!
# Specified homotopies under composite cofiber restriction

For images closed under incoming and outgoing edges, restricting a
specified null or square homotopy successively gives the same homotopy
as restriction along the composite.

The maps out of cofibers defined by these null homotopies coincide.
The cofiber maps induced by the square homotopies commute with the
canonical restriction comparisons.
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
  [e₁.IsTruncGE] [e₁.IsTruncLE] [e₂.IsTruncGE] [e₂.IsTruncLE]

/-- The native restricted null homotopies have identical components
through both embeddings and through their composite. -/
theorem restrictionDescNullHomotopyClosed_comp
    {F G K : HomologicalComplex C c₂} (φ : F ⟶ G) (α : G ⟶ K)
    (H : Homotopy (φ ≫ α) 0) :
    restrictionDescNullHomotopyClosed (e₁.comp e₂) φ α H =
      restrictionDescNullHomotopyClosed e₁ (HomologicalComplex.restrictionMap φ e₂)
        (HomologicalComplex.restrictionMap α e₂) (restrictionDescNullHomotopyClosed e₂ φ α H) := by
  ext i j
  simp only [restrictionDescNullHomotopyClosed_hom, ComplexShape.Embedding.comp_f]

/-- The maps out of cofibers defined by the restricted null homotopies
agree for successive and composite restriction, including boundary indices. -/
theorem restrictionDesc_comp
    {F G K : HomologicalComplex C c₂} (φ : F ⟶ G) (α : G ⟶ K)
    (H : Homotopy (φ ≫ α) 0) :
    desc (HomologicalComplex.restrictionMap φ (e₁.comp e₂))
        (HomologicalComplex.restrictionMap α (e₁.comp e₂))
        (restrictionDescNullHomotopyClosed (e₁.comp e₂) φ α H) =
      desc (HomologicalComplex.restrictionMap (HomologicalComplex.restrictionMap φ e₂) e₁)
        (HomologicalComplex.restrictionMap (HomologicalComplex.restrictionMap α e₂) e₁)
        (restrictionDescNullHomotopyClosed e₁ (HomologicalComplex.restrictionMap φ e₂)
          (HomologicalComplex.restrictionMap α e₂) (restrictionDescNullHomotopyClosed e₂ φ α H)) := by
  exact congrArg (fun H => desc (HomologicalComplex.restrictionMap φ (e₁.comp e₂))
    (HomologicalComplex.restrictionMap α (e₁.comp e₂)) H)
      (restrictionDescNullHomotopyClosed_comp e₁ e₂ φ α H)

section HomotopySquare

variable {F G F' G' : HomologicalComplex C c₂} {φ : F ⟶ G} {ψ : F' ⟶ G'}
  {a : F ⟶ F'} {b : G ⟶ G'} (H : Homotopy (φ ≫ b) (a ≫ ψ))

/-- Restriction retains exactly the supplied square homotopy under either
parenthesization of the native index restrictions. -/
theorem restrictionSquareHomotopyClosed_comp :
    restrictionSquareHomotopyClosed (e₁.comp e₂) H =
      restrictionSquareHomotopyClosed e₁ (restrictionSquareHomotopyClosed e₂ H) := by
  ext i j
  simp only [restrictionSquareHomotopyClosed_hom, ComplexShape.Embedding.comp_f]

/-- The native cofiber map of the successively restricted square is
compatible with the two canonical source restriction comparisons. -/
@[reassoc]
theorem restrictionIso_comp_homotopySquare :
    HomologicalComplex.restrictionMap (mapOfHomotopyAnyShape H) (e₁.comp e₂) ≫
        (restrictionIso ψ (e₁.comp e₂)).hom =
      HomologicalComplex.restrictionMap (restrictionIso φ e₂).hom e₁ ≫
        (restrictionIso (HomologicalComplex.restrictionMap φ e₂) e₁).hom ≫
        mapOfHomotopyAnyShape (restrictionSquareHomotopyClosed e₁
          (restrictionSquareHomotopyClosed e₂ H)) := by
  have hc := restrictionIso_homotopySquare_naturality_anyShape (e₁.comp e₂) H
  rw [restrictionIso_comp_anyShape e₁ e₂ φ, restrictionSquareHomotopyClosed_comp e₁ e₂ H] at hc
  simpa only [Category.assoc] using hc

end HomotopySquare

end HomologicalComplex.homotopyCofiber
