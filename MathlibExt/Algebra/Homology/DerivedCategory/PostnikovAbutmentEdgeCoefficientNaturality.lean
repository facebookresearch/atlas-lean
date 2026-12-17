/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.PostnikovCanonicalInfinityCoefficientNaturality
public import MathlibExt.Algebra.Homology.DerivedCategory.NativeRightDerivedPostnikovInfinityEdges

/-!
# Coefficient naturality of the original Postnikov abutment edges

The first supported row uses the canonical zero-source image-grade
chart and the image inclusion into ordinary cohomology. The zero first
column uses the inverse full image inclusion and the canonical infinity
quotient reader. Their original maps commute with the coefficient
transformation throughout.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits
open CategoryTheory.SpectralSequence

namespace CategoryTheory.Functor

universe uC vC wC uA vA wA

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  [HasDerivedCategory.{wC} C] [EnoughInjectives C]
  {A : Type uA} [Category.{vA} A] [Abelian A] [HasDerivedCategory.{wA} A]
  [LocallySmall.{vA} A] [WellPowered.{vA} A]
  [HasWidePullbacks.{vA} A] [HasCoproducts.{vA} A]
  {G G' : C ⥤ A} [G.Additive] [G'.Additive]

/-- **First supported-row coefficient square.** The original
infinity-to-first-image chart is natural in the coefficient functor,
using the input's zero lower truncation image.

Source: derived here. -/
@[reassoc]
theorem nativeRightDerivedPostnikovFirstRowInfinityIso_coefficient_naturality
    (τ : G ⟶ G') (X : DerivedCategory.Plus C) (a : ℤ) [X.IsGE a]
    (p : ℤ) (hp : 0 ≤ p) :
    nativeInfinityMap (nativeRightDerivedPostnikovCoefficientSpectralSequenceMap τ X) (p, a) ≫
        (G'.nativeRightDerivedPostnikovFirstRowInfinityIso X a p hp).hom =
      (G.nativeRightDerivedPostnikovFirstRowInfinityIso X a p hp).hom ≫
        (nativeRightDerivedPostnikovFilteredCoefficientMap τ X (p + a)).natTrans.app (a + 1) := by
  have h₀ := nativeRightDerivedPostnikovInfinityCanonicalGradeIso_coefficient_naturality
    τ X a p a hp le_rfl
  have h₁ := FilteredObject.zeroSourceGradedPieceIso_coefficient
    (homOfLE (show a ≤ a + 1 by omega))
    (nativeRightDerivedPostnikovFilteredCoefficientMap τ X (p + a))
    (G.nativeRightDerivedPostnikovFilteredObject_isZero X a (p + a) a le_rfl)
    (G'.nativeRightDerivedPostnikovFilteredObject_isZero X a (p + a) a le_rfl)
  unfold nativeRightDerivedPostnikovFirstRowInfinityIso
  simp only [Iso.trans_hom]
  calc
    _ = (nativeInfinityMap (nativeRightDerivedPostnikovCoefficientSpectralSequenceMap τ X) (p, a) ≫
        (G'.nativeRightDerivedPostnikovInfinityCanonicalGradeIso X a p a hp le_rfl).hom) ≫
        (FilteredObject.zeroSourceGradedPieceIso (homOfLE (show a ≤ a + 1 by omega))
          (G'.nativeRightDerivedPostnikovFilteredObject X (p + a))
          (G'.nativeRightDerivedPostnikovFilteredObject_isZero X a (p + a) a le_rfl)).hom := by
      simp only [Category.assoc]
    _ = ((G.nativeRightDerivedPostnikovInfinityCanonicalGradeIso X a p a hp le_rfl).hom ≫
        FilteredObject.gradedPieceMap (homOfLE (show a ≤ a + 1 by omega))
          (nativeRightDerivedPostnikovFilteredCoefficientMap τ X (p + a))) ≫
        (FilteredObject.zeroSourceGradedPieceIso (homOfLE (show a ≤ a + 1 by omega))
          (G'.nativeRightDerivedPostnikovFilteredObject X (p + a))
          (G'.nativeRightDerivedPostnikovFilteredObject_isZero X a (p + a) a le_rfl)).hom := by
      rw [h₀]
    _ = _ := by rw [Category.assoc, h₁]; simp only [Category.assoc]

/-- **First-row ordinary abutment edge square.** The genuine
infinity map and \(H^{p+a}(R^+\tau_X)\) commute with the original
inclusion edge into ordinary right-derived cohomology.

Source: derived here. -/
@[reassoc]
theorem nativeRightDerivedPostnikovFirstRowEdge_coefficient_naturality
    (τ : G ⟶ G') (X : DerivedCategory.Plus C) (a : ℤ) [X.IsGE a]
    (p : ℤ) (hp : 0 ≤ p) :
    nativeInfinityMap (nativeRightDerivedPostnikovCoefficientSpectralSequenceMap τ X) (p, a) ≫
        G'.nativeRightDerivedPostnikovFirstRowEdge X a p hp =
      G.nativeRightDerivedPostnikovFirstRowEdge X a p hp ≫
        (DerivedCategory.Plus.homologyFunctor A (p + a)).map (τ.rightDerivedFunctorPlus.app X) := by
  have h₀ := nativeRightDerivedPostnikovFirstRowInfinityIso_coefficient_naturality τ X a p hp
  have h₁ := nativeRightDerivedPostnikovFilteredCoefficientMap_ι τ X (p + a) (a + 1)
  unfold nativeRightDerivedPostnikovFirstRowEdge
  calc
    _ = (nativeInfinityMap (nativeRightDerivedPostnikovCoefficientSpectralSequenceMap τ X) (p, a) ≫
        (G'.nativeRightDerivedPostnikovFirstRowInfinityIso X a p hp).hom) ≫
        (G'.nativeRightDerivedPostnikovFilteredObject X (p + a)).filtration.ι.app (a + 1) := by
      simp only [Category.assoc]
    _ = ((G.nativeRightDerivedPostnikovFirstRowInfinityIso X a p hp).hom ≫
        (nativeRightDerivedPostnikovFilteredCoefficientMap τ X (p + a)).natTrans.app (a + 1)) ≫
        (G'.nativeRightDerivedPostnikovFilteredObject X (p + a)).filtration.ι.app (a + 1) := by
      rw [h₀]
    _ = _ := by rw [Category.assoc, h₁]; simp only [Category.assoc]

/-- **Full-image upper-cut coefficient square.** The existing
isomorphism at cut \(q+1\) is the original image inclusion and
commutes with the ordinary cohomology coefficient map.

Source: derived here. -/
@[reassoc]
theorem nativeRightDerivedPostnikovZeroColumnUpperIso_coefficient_naturality
    (τ : G ⟶ G') (X : DerivedCategory.Plus C) (q : ℤ) :
    (nativeRightDerivedPostnikovFilteredCoefficientMap τ X q).natTrans.app (q + 1) ≫
        (G'.nativeRightDerivedPostnikovZeroColumnUpperIso X q).hom =
      (G.nativeRightDerivedPostnikovZeroColumnUpperIso X q).hom ≫
        (DerivedCategory.Plus.homologyFunctor A q).map (τ.rightDerivedFunctorPlus.app X) :=
  nativeRightDerivedPostnikovFilteredCoefficientMap_ι τ X q (q + 1)

/-- **Zero-column infinity reader coefficient square.** The
normalized canonical quotient reader keeps the same infinity map
and the original upper truncation-image coefficient component.

Source: derived here. -/
@[reassoc]
theorem nativeRightDerivedPostnikovZeroColumnInfinityReader_coefficient_naturality
    (τ : G ⟶ G') (X : DerivedCategory.Plus C) (a q : ℤ) [X.IsGE a] (hq : a ≤ q) :
    (nativeRightDerivedPostnikovFilteredCoefficientMap τ X q).natTrans.app (q + 1) ≫
        G'.nativeRightDerivedPostnikovZeroColumnInfinityReader X a q hq =
      G.nativeRightDerivedPostnikovZeroColumnInfinityReader X a q hq ≫
        nativeInfinityMap (nativeRightDerivedPostnikovCoefficientSpectralSequenceMap τ X)
          (0, q) := by
  simpa only [zero_add, nativeRightDerivedPostnikovZeroColumnInfinityReader] using
    nativeRightDerivedPostnikovCanonicalInfinityReader_coefficient_naturality
      τ X a 0 q le_rfl hq

/-- **Zero-column ordinary abutment edge square.** The map
\(H^q(R^+\tau_X)\) and the genuine infinity map commute with the
original quotient edge from ordinary right-derived cohomology.

Source: derived here. -/
@[reassoc]
theorem nativeRightDerivedPostnikovZeroColumnEdge_coefficient_naturality
    (τ : G ⟶ G') (X : DerivedCategory.Plus C) (a q : ℤ) [X.IsGE a] (hq : a ≤ q) :
    (DerivedCategory.Plus.homologyFunctor A q).map (τ.rightDerivedFunctorPlus.app X) ≫
        G'.nativeRightDerivedPostnikovZeroColumnEdge X a q hq =
      G.nativeRightDerivedPostnikovZeroColumnEdge X a q hq ≫
        nativeInfinityMap (nativeRightDerivedPostnikovCoefficientSpectralSequenceMap τ X)
          (0, q) := by
  have h₀ := nativeRightDerivedPostnikovZeroColumnUpperIso_coefficient_naturality τ X q
  have h₁ := nativeRightDerivedPostnikovZeroColumnInfinityReader_coefficient_naturality τ X a q hq
  let eG := G.nativeRightDerivedPostnikovZeroColumnUpperIso X q
  let eG' := G'.nativeRightDerivedPostnikovZeroColumnUpperIso X q
  have hi : (DerivedCategory.Plus.homologyFunctor A q).map (τ.rightDerivedFunctorPlus.app X) ≫
      eG'.inv = eG.inv ≫
        (nativeRightDerivedPostnikovFilteredCoefficientMap τ X q).natTrans.app (q + 1) := by
    have ht := congrArg (fun f => eG.inv ≫ f ≫ eG'.inv) h₀
    simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id,
      Category.comp_id] using ht.symm
  unfold nativeRightDerivedPostnikovZeroColumnEdge
  calc
    _ = ((DerivedCategory.Plus.homologyFunctor A q).map (τ.rightDerivedFunctorPlus.app X) ≫
        eG'.inv) ≫ G'.nativeRightDerivedPostnikovZeroColumnInfinityReader X a q hq := by
      simp only [Category.assoc]
    _ = (eG.inv ≫ (nativeRightDerivedPostnikovFilteredCoefficientMap τ X q).natTrans.app (q + 1)) ≫
        G'.nativeRightDerivedPostnikovZeroColumnInfinityReader X a q hq := by rw [hi]
    _ = _ := by rw [Category.assoc, h₁]; simp only [Category.assoc]

end CategoryTheory.Functor
