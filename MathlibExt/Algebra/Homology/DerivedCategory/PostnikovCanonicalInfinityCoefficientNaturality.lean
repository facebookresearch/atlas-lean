/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.PostnikovCanonicalImageCoefficientNaturality
public import MathlibExt.Algebra.Homology.DerivedCategory.PostnikovStableWindowCoefficientNaturality

/-!
# Coefficient naturality of the canonical infinity grade and its reader

The original infinity-to-image-grade square transports through the
existing equal-image filtration isomorphism. Its inverse and the native
quotient projection give the canonical level-to-infinity reader square.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits
open CategoryTheory.SpectralSequence CategoryTheory.Triangulated.TStructure

namespace CategoryTheory.Functor

universe uC vC wC uA vA wA

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  [HasDerivedCategory.{wC} C] [EnoughInjectives C]
  {A : Type uA} [Category.{vA} A] [Abelian A] [HasDerivedCategory.{wA} A]
  [LocallySmall.{vA} A] [WellPowered.{vA} A]
  [HasWidePullbacks.{vA} A] [HasCoproducts.{vA} A]
  {G G' : C ⥤ A} [G.Additive] [G'.Additive]

/-- **Canonical infinity-grade coefficient square.** The genuine
infinity map commutes with the original canonical truncation-image
grade comparison, under the actual lower support of the input.

Source: derived here. -/
@[reassoc]
theorem nativeRightDerivedPostnikovInfinityCanonicalGradeIso_coefficient_naturality
    (τ : G ⟶ G') (X : DerivedCategory.Plus C) (a : ℤ) [X.IsGE a]
    (p q : ℤ) (hp : 0 ≤ p) (hq : a ≤ q) :
    nativeInfinityMap (nativeRightDerivedPostnikovCoefficientSpectralSequenceMap τ X) (p, q) ≫
        (G'.nativeRightDerivedPostnikovInfinityCanonicalGradeIso X a p q hp hq).hom =
      (G.nativeRightDerivedPostnikovInfinityCanonicalGradeIso X a p q hp hq).hom ≫
        FilteredObject.gradedPieceMap (homOfLE (show q ≤ q + 1 by omega))
          (nativeRightDerivedPostnikovFilteredCoefficientMap τ X (p + q)) := by
  have h₀ := nativeRightDerivedPostnikovInfinityImageGradeIso_coefficient_naturality
    τ X a p q hp hq
  have h₁ := nativeRightDerivedPostnikovCanonicalFiltrationIso_grade_coefficient_naturality
    τ X (p + q) q
  change nativeInfinityMap (nativeRightDerivedPostnikovCoefficientSpectralSequenceMap τ X) (p, q) ≫
      ((G'.nativeRightDerivedPostnikovInfinityImageGradeIso X a p q hp hq).hom ≫
        ((FilteredObject.gradedPieceFunctor (homOfLE (show q ≤ q + 1 by omega))).mapIso
          (G'.nativeRightDerivedPostnikovCanonicalFiltrationIso X (p + q))).hom) =
    ((G.nativeRightDerivedPostnikovInfinityImageGradeIso X a p q hp hq).hom ≫
      ((FilteredObject.gradedPieceFunctor (homOfLE (show q ≤ q + 1 by omega))).mapIso
        (G.nativeRightDerivedPostnikovCanonicalFiltrationIso X (p + q))).hom) ≫
      FilteredObject.gradedPieceMap (homOfLE (show q ≤ q + 1 by omega))
        (nativeRightDerivedPostnikovFilteredCoefficientMap τ X (p + q))
  calc
    _ = (nativeInfinityMap (nativeRightDerivedPostnikovCoefficientSpectralSequenceMap τ X) (p, q) ≫
        (G'.nativeRightDerivedPostnikovInfinityImageGradeIso X a p q hp hq).hom) ≫
        ((FilteredObject.gradedPieceFunctor (homOfLE (show q ≤ q + 1 by omega))).mapIso
          (G'.nativeRightDerivedPostnikovCanonicalFiltrationIso X (p + q))).hom := by
      simp only [Category.assoc]
    _ = ((G.nativeRightDerivedPostnikovInfinityImageGradeIso X a p q hp hq).hom ≫
        Abelian.SpectralObject.stableIntervalImageGradeMap
          (nativeRightDerivedPostnikovCoefficientMap τ X) (p + q)
          (show (q : EInt) ≤ ((q + 1 : ℤ) : EInt) by simp)) ≫
        ((FilteredObject.gradedPieceFunctor (homOfLE (show q ≤ q + 1 by omega))).mapIso
          (G'.nativeRightDerivedPostnikovCanonicalFiltrationIso X (p + q))).hom := by rw [h₀]
    _ = _ := by
      rw [Category.assoc, h₁]
      simp only [Category.assoc]

/-- **Inverse canonical infinity-grade coefficient square.** The
computed inverse grade reader retains the same coefficient map of the
original infinity object.

Source: derived here. -/
@[reassoc]
theorem nativeRightDerivedPostnikovInfinityCanonicalGradeIso_inv_coefficient_naturality
    (τ : G ⟶ G') (X : DerivedCategory.Plus C) (a : ℤ) [X.IsGE a]
    (p q : ℤ) (hp : 0 ≤ p) (hq : a ≤ q) :
    FilteredObject.gradedPieceMap (homOfLE (show q ≤ q + 1 by omega))
        (nativeRightDerivedPostnikovFilteredCoefficientMap τ X (p + q)) ≫
        (G'.nativeRightDerivedPostnikovInfinityCanonicalGradeIso X a p q hp hq).inv =
      (G.nativeRightDerivedPostnikovInfinityCanonicalGradeIso X a p q hp hq).inv ≫
        nativeInfinityMap (nativeRightDerivedPostnikovCoefficientSpectralSequenceMap τ X)
          (p, q) := by
  have h := nativeRightDerivedPostnikovInfinityCanonicalGradeIso_coefficient_naturality
    τ X a p q hp hq
  have ht := congrArg
    (fun f => (G.nativeRightDerivedPostnikovInfinityCanonicalGradeIso X a p q hp hq).inv ≫ f ≫
      (G'.nativeRightDerivedPostnikovInfinityCanonicalGradeIso X a p q hp hq).inv) h
  simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id,
    Category.comp_id] using ht.symm

/-- **Canonical level-to-infinity reader square.** The original
quotient projection from the upper truncation image, followed by the
computed infinity-grade inverse, is natural in the coefficient functor.

Source: derived here. -/
@[reassoc]
theorem nativeRightDerivedPostnikovCanonicalInfinityReader_coefficient_naturality
    (τ : G ⟶ G') (X : DerivedCategory.Plus C) (a : ℤ) [X.IsGE a]
    (p q : ℤ) (hp : 0 ≤ p) (hq : a ≤ q) :
    (nativeRightDerivedPostnikovFilteredCoefficientMap τ X (p + q)).natTrans.app (q + 1) ≫
        G'.nativeRightDerivedPostnikovCanonicalInfinityReader X a p q hp hq =
      G.nativeRightDerivedPostnikovCanonicalInfinityReader X a p q hp hq ≫
        nativeInfinityMap (nativeRightDerivedPostnikovCoefficientSpectralSequenceMap τ X)
          (p, q) := by
  have h₀ := FilteredObject.gradedPieceMap_π (homOfLE (show q ≤ q + 1 by omega))
    (nativeRightDerivedPostnikovFilteredCoefficientMap τ X (p + q))
  have h₁ := nativeRightDerivedPostnikovInfinityCanonicalGradeIso_inv_coefficient_naturality
    τ X a p q hp hq
  unfold nativeRightDerivedPostnikovCanonicalInfinityReader
  calc
    _ = ((nativeRightDerivedPostnikovFilteredCoefficientMap τ X (p + q)).natTrans.app (q + 1) ≫
        cokernel.π ((G'.nativeRightDerivedPostnikovFilteredObject X (p + q)).filtration.diagram.map
          (homOfLE (show q ≤ q + 1 by omega)))) ≫
        (G'.nativeRightDerivedPostnikovInfinityCanonicalGradeIso X a p q hp hq).inv := by
      simp only [Category.assoc]
    _ = (cokernel.π ((G.nativeRightDerivedPostnikovFilteredObject X (p + q)).filtration.diagram.map
        (homOfLE (show q ≤ q + 1 by omega))) ≫
        FilteredObject.gradedPieceMap (homOfLE (show q ≤ q + 1 by omega))
          (nativeRightDerivedPostnikovFilteredCoefficientMap τ X (p + q))) ≫
        (G'.nativeRightDerivedPostnikovInfinityCanonicalGradeIso X a p q hp hq).inv := by rw [← h₀]
    _ = _ := by rw [Category.assoc, h₁]; simp only [Category.assoc]

end CategoryTheory.Functor
