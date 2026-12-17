/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.PostnikovCoefficientNaturality
public import MathlibExt.Algebra.Homology.DerivedCategory.NativeRightDerivedPostnikovCanonicalInfinity
public import MathlibExt.Algebra.Homology.SpectralObject.AbutmentImageNaturality

/-!
# Coefficient maps of the canonical truncation-image filtration

Naturality of the derived coefficient transformation on
\(\tau^{<q}X\to X\) gives the actual map of truncation images.
The existing equal-image comparison carries the spectral image cut map
to this canonical map, with its original monic inclusion preserved.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits
open CategoryTheory.Triangulated.TStructure

namespace CategoryTheory.Functor

universe uC vC wC uA vA wA

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  [HasDerivedCategory.{wC} C] [EnoughInjectives C]
  {A : Type uA} [Category.{vA} A] [Abelian A] [HasDerivedCategory.{wA} A]
  {G G' : C ⥤ A} [G.Additive] [G'.Additive]

/-- **Original upper-truncation coefficient square.** The square is
induced by \(R^+\tau\) on the canonical map \(\tau^{<q}X\to X\),
after applying degree-\(n\) cohomology.

Source: derived here. -/
def nativeRightDerivedPostnikovTruncLTCoefficientSquare
    (τ : G ⟶ G') (X : DerivedCategory.Plus C) (q n : ℤ) :
    Arrow.mk (G.nativeRightDerivedPostnikovTruncLTMap X q n) ⟶
      Arrow.mk (G'.nativeRightDerivedPostnikovTruncLTMap X q n) :=
  Arrow.homMk
    ((DerivedCategory.Plus.homologyFunctor A n).map
      (τ.rightDerivedFunctorPlus.app
        (((DerivedCategory.Plus.TStructure.t (C := C)).truncLT q).obj X)))
    ((DerivedCategory.Plus.homologyFunctor A n).map (τ.rightDerivedFunctorPlus.app X))
    (by
      simpa only [nativeRightDerivedPostnikovTruncLTMap,
        ← Functor.map_comp] using
        congrArg (fun f => (DerivedCategory.Plus.homologyFunctor A n).map f)
          (τ.rightDerivedFunctorPlus.naturality
            (((DerivedCategory.Plus.TStructure.t (C := C)).truncLTι q).app X)).symm)

/-- **Canonical filtered coefficient map.** Its underlying morphism
is \(H^n(R^+\tau_X)\), and every filtration component is the map on
the image of the original upper-truncation morphism.

Source: derived here. -/
def nativeRightDerivedPostnikovFilteredCoefficientMap
    (τ : G ⟶ G') (X : DerivedCategory.Plus C) (n : ℤ) :
    G.nativeRightDerivedPostnikovFilteredObject X n ⟶
      G'.nativeRightDerivedPostnikovFilteredObject X n :=
  FilteredObject.homMk
    ((DerivedCategory.Plus.homologyFunctor A n).map (τ.rightDerivedFunctorPlus.app X))
    (fun q => image.map (nativeRightDerivedPostnikovTruncLTCoefficientSquare τ X q n))
    (fun q => image.map_ι (nativeRightDerivedPostnikovTruncLTCoefficientSquare τ X q n))

/-- **Underlying canonical coefficient map.** Forgetting the
filtration retains the original ordinary cohomology map.

Source: derived here. -/
@[simp]
theorem nativeRightDerivedPostnikovFilteredCoefficientMap_hom
    (τ : G ⟶ G') (X : DerivedCategory.Plus C) (n : ℤ) :
    (nativeRightDerivedPostnikovFilteredCoefficientMap τ X n).hom =
      (DerivedCategory.Plus.homologyFunctor A n).map (τ.rightDerivedFunctorPlus.app X) := rfl

/-- **Canonical cut inclusion square.** The map on each upper
truncation image commutes with its original inclusion into ordinary
right-derived cohomology.

Source: derived here. -/
@[reassoc]
theorem nativeRightDerivedPostnikovFilteredCoefficientMap_ι
    (τ : G ⟶ G') (X : DerivedCategory.Plus C) (n q : ℤ) :
    (nativeRightDerivedPostnikovFilteredCoefficientMap τ X n).natTrans.app q ≫
        (G'.nativeRightDerivedPostnikovFilteredObject X n).filtration.ι.app q =
      (G.nativeRightDerivedPostnikovFilteredObject X n).filtration.ι.app q ≫
        (DerivedCategory.Plus.homologyFunctor A n).map (τ.rightDerivedFunctorPlus.app X) :=
  (nativeRightDerivedPostnikovFilteredCoefficientMap τ X n).comm q

/-- **Equal-image coefficient square.** The existing identification
of the spectral cut image with the canonical truncation image
intertwines their two induced coefficient maps. Equality of the
original maps and the monic image inclusions determine this square.

Source: derived here. -/
@[reassoc]
theorem nativeRightDerivedPostnikovImageTermIso_coefficient_naturality
    (τ : G ⟶ G') (X : DerivedCategory.Plus C) (n q : ℤ) :
    Abelian.SpectralObject.abutmentImageCutMap
        (nativeRightDerivedPostnikovCoefficientMap τ X) n (q : EInt) ≫
        (G'.nativeRightDerivedPostnikovImageTermIso X n q).hom =
      (G.nativeRightDerivedPostnikovImageTermIso X n q).hom ≫
        (nativeRightDerivedPostnikovFilteredCoefficientMap τ X n).natTrans.app q := by
  apply (cancel_mono
    ((G'.nativeRightDerivedPostnikovFilteredObject X n).filtration.ι.app q)).mp
  have hG := image.eq_fac (G.nativeRightDerivedPostnikovSpectralStepMap_eq X n q)
  have hG' := image.eq_fac (G'.nativeRightDerivedPostnikovSpectralStepMap_eq X n q)
  change image.ι ((G.nativeRightDerivedPostnikovSpectralObject X).
      stableIntervalStepToAbutment n (q : EInt)) =
    (G.nativeRightDerivedPostnikovImageTermIso X n q).hom ≫
      (G.nativeRightDerivedPostnikovFilteredObject X n).filtration.ι.app q at hG
  change image.ι ((G'.nativeRightDerivedPostnikovSpectralObject X).
      stableIntervalStepToAbutment n (q : EInt)) =
    (G'.nativeRightDerivedPostnikovImageTermIso X n q).hom ≫
      (G'.nativeRightDerivedPostnikovFilteredObject X n).filtration.ι.app q at hG'
  calc
    _ = Abelian.SpectralObject.abutmentImageCutMap
        (nativeRightDerivedPostnikovCoefficientMap τ X) n (q : EInt) ≫
        image.ι ((G'.nativeRightDerivedPostnikovSpectralObject X).
          stableIntervalStepToAbutment n (q : EInt)) := by
      rw [Category.assoc, ← hG']
    _ = image.ι ((G.nativeRightDerivedPostnikovSpectralObject X).
        stableIntervalStepToAbutment n (q : EInt)) ≫
        (DerivedCategory.Plus.homologyFunctor A n).map (τ.rightDerivedFunctorPlus.app X) := by
      rw [Abelian.SpectralObject.abutmentImageCutMap_ι]
      simp only [Abelian.SpectralObject.abutmentImageUnderlyingMap,
        nativeRightDerivedPostnikovCoefficientMap_hom_app]
    _ = ((G.nativeRightDerivedPostnikovImageTermIso X n q).hom ≫
        (G.nativeRightDerivedPostnikovFilteredObject X n).filtration.ι.app q) ≫
        (DerivedCategory.Plus.homologyFunctor A n).map (τ.rightDerivedFunctorPlus.app X) := by
      rw [← hG]
    _ = _ := by
      rw [Category.assoc, ← nativeRightDerivedPostnikovFilteredCoefficientMap_ι]
      simp only [Category.assoc]

/-- **Filtered spectral-image coefficient map.** Reindexing the
existing spectral abutment map along the integer cuts, and retaining
its ordinary cohomology target, gives the actual filtered source map.

Source: derived here. -/
def nativeRightDerivedPostnikovAbutmentCoefficientMap
    (τ : G ⟶ G') (X : DerivedCategory.Plus C) (n : ℤ) :
    G.nativeRightDerivedPostnikovAbutmentFiltration X n ⟶
      G'.nativeRightDerivedPostnikovAbutmentFiltration X n :=
  FilteredObject.homMk
    ((DerivedCategory.Plus.homologyFunctor A n).map (τ.rightDerivedFunctorPlus.app X))
    (fun q => Abelian.SpectralObject.abutmentImageCutMap
      (nativeRightDerivedPostnikovCoefficientMap τ X) n (q : EInt))
    (by
      intro q
      simpa only [Abelian.SpectralObject.abutmentImageUnderlyingMap,
        nativeRightDerivedPostnikovCoefficientMap_hom_app, Category.comp_id, Category.id_comp] using
        (Abelian.SpectralObject.abutmentImageCutMap_ι
          (nativeRightDerivedPostnikovCoefficientMap τ X) n (q : EInt)))

/-- **Canonical filtration coefficient square.** The existing
isomorphism between the spectral-image and truncation-image filtrations
commutes with their actual coefficient maps. Its underlying square is
the ordinary cohomology coefficient square.

Source: derived here. -/
@[reassoc]
theorem nativeRightDerivedPostnikovCanonicalFiltrationIso_coefficient_naturality
    (τ : G ⟶ G') (X : DerivedCategory.Plus C) (n : ℤ) :
    nativeRightDerivedPostnikovAbutmentCoefficientMap τ X n ≫
        (G'.nativeRightDerivedPostnikovCanonicalFiltrationIso X n).hom =
      (G.nativeRightDerivedPostnikovCanonicalFiltrationIso X n).hom ≫
        nativeRightDerivedPostnikovFilteredCoefficientMap τ X n := by
  apply FilteredObject.hom_ext
  change (DerivedCategory.Plus.homologyFunctor A n).map (τ.rightDerivedFunctorPlus.app X) ≫
      𝟙 _ = 𝟙 _ ≫ (DerivedCategory.Plus.homologyFunctor A n).map
      (τ.rightDerivedFunctorPlus.app X)
  simp only [Category.comp_id, Category.id_comp]

/-- **Canonical grade coefficient square.** Applying the original
graded-piece functor to the filtered coefficient square gives the
actual map on the canonical truncation image quotient.

Source: derived here. -/
@[reassoc]
theorem nativeRightDerivedPostnikovCanonicalFiltrationIso_grade_coefficient_naturality
    (τ : G ⟶ G') (X : DerivedCategory.Plus C) (n q : ℤ) :
    FilteredObject.gradedPieceMap (homOfLE (show q ≤ q + 1 by omega))
        (nativeRightDerivedPostnikovAbutmentCoefficientMap τ X n) ≫
        ((FilteredObject.gradedPieceFunctor (homOfLE (show q ≤ q + 1 by omega))).mapIso
          (G'.nativeRightDerivedPostnikovCanonicalFiltrationIso X n)).hom =
      ((FilteredObject.gradedPieceFunctor (homOfLE (show q ≤ q + 1 by omega))).mapIso
        (G.nativeRightDerivedPostnikovCanonicalFiltrationIso X n)).hom ≫
        FilteredObject.gradedPieceMap (homOfLE (show q ≤ q + 1 by omega))
          (nativeRightDerivedPostnikovFilteredCoefficientMap τ X n) := by
  have h := congrArg
    (fun f => (FilteredObject.gradedPieceFunctor
      (homOfLE (show q ≤ q + 1 by omega))).map f)
    (nativeRightDerivedPostnikovCanonicalFiltrationIso_coefficient_naturality τ X n)
  simpa only [Functor.map_comp] using h

end CategoryTheory.Functor
