/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.PartialTotalFirstPageNaturality
public import MathlibExt.Algebra.Homology.SpectralObject.SpectralSequenceMap

/-!
# Naturality of the original second-page homology comparison

The existing full spectral-sequence morphism of the actual mapping-cone
spectral-object map retains all native page maps and successor homology
equations. Its first-page restriction intertwines the proved normalized row
coordinates. Native restriction homology and the original successor equation
therefore prove the second-page comparison square with horizontal homology
of vertical homology.

The full sequence map is reused, not constructed through the comparison.
No first-page, second-page or successor compatibility equation is an input.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe v u

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C]
  {K L : HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ)}

local notation "core" => CategoryTheory.Abelian.SpectralObject.coreE₁IncreasingHomologicalNat

/-- The existing native full sequence map of the original spectral-object
morphism induced by a bicomplex map. -/
abbrev partialTotalSpectralSequenceMap (φ : K ⟶ L) :
    K.partialTotalSpectralObject.spectralSequence core ⟶
      L.partialTotalSpectralObject.spectralSequence core :=
  (horizontalCompleteFiltrationSpectralObjectMap φ).spectralSequenceMap core

/-- Every page map is the original fixed-page spectral-object map. -/
@[simp]
theorem partialTotalSpectralSequenceMap_hom (φ : K ⟶ L) (r : ℤ) (hr : 1 ≤ r) :
    (partialTotalSpectralSequenceMap φ).hom r hr =
      (horizontalCompleteFiltrationSpectralObjectMap φ).spectralSequencePageMap core r hr := rfl

/-- Restrict the actual first-page map to its fixed vertical row. -/
def partialTotalFirstPageRowComplexMap (φ : K ⟶ L) (q : ℕ) :
    K.partialTotalFirstPageRowComplex q ⟶ L.partialTotalFirstPageRowComplex q :=
  HomologicalComplex.restrictionMap ((partialTotalSpectralSequenceMap φ).hom 1 (by omega))
    (partialTotalFirstPageRowEmbedding q)

/-- The original first-page row complex comparison is natural under the
actual restricted page map and Main's shape-generic vertical-homology map. -/
@[reassoc]
theorem partialTotalFirstPageRowComplexIsoOfShapes_hom_naturality (φ : K ⟶ L) (q : ℕ) :
    partialTotalFirstPageRowComplexMap φ q ≫
        (L.partialTotalFirstPageRowComplexIsoOfShapes q).hom =
      (K.partialTotalFirstPageRowComplexIsoOfShapes q).hom ≫
        verticalHomologyComplexMapOfShapes φ q := by
  apply HomologicalComplex.Hom.ext
  funext p
  exact partialTotalFirstPageVerticalHomologyIso_hom_bicomplex_naturality φ p q

/-- The actual second-page comparison commutes with a bicomplex morphism.
Its right side is the native horizontal homology map of vertical homology. -/
@[reassoc]
theorem partialTotalSecondPageVerticalHorizontalHomologyIso_hom_naturality
    (φ : K ⟶ L) (p q : ℕ) :
    ((partialTotalSpectralSequenceMap φ).hom 2 (by omega)).f (p, q) ≫
        (L.partialTotalSecondPageVerticalHorizontalHomologyIso p q).hom =
      (K.partialTotalSecondPageVerticalHorizontalHomologyIso p q).hom ≫
        HomologicalComplex.homologyMap (verticalHomologyComplexMapOfShapes φ q) p := by
  let eK := (K.partialTotalSpectralObject.spectralSequence core).iso 1 2 (p, q)
  let eL := (L.partialTotalSpectralObject.spectralSequence core).iso 1 2 (p, q)
  have hSuccessor := (partialTotalSpectralSequenceMap φ).comm 1 2 (p, q) rfl (by omega)
  have hSuccessorInv :
      ((partialTotalSpectralSequenceMap φ).hom 2 (by omega)).f (p, q) ≫ eL.inv =
        eK.inv ≫ HomologicalComplex.homologyMap
          ((partialTotalSpectralSequenceMap φ).hom 1 (by omega)) (p, q) := by
    have h := ((eK.inv ≫= hSuccessor) =≫ eL.inv).symm
    simpa only [eK, eL, Category.assoc, Iso.inv_hom_id_assoc,
      Iso.hom_inv_id, Category.comp_id] using h
  have hRestriction :
      HomologicalComplex.homologyMap
          ((partialTotalSpectralSequenceMap φ).hom 1 (by omega)) (p, q) ≫
        (L.partialTotalFirstPageRowHomologyIso p q).inv =
      (K.partialTotalFirstPageRowHomologyIso p q).inv ≫
        HomologicalComplex.homologyMap (partialTotalFirstPageRowComplexMap φ q) p := by
    simpa only [partialTotalFirstPageRowHomologyIso, partialTotalFirstPageRowComplexMap] using
      HomologicalComplex.restrictionHomologyIsoAt_inv_naturality
        (e := partialTotalFirstPageRowEmbedding q)
        ((partialTotalSpectralSequenceMap φ).hom 1 (by omega)) p
        ((partialTotalFirstPageRowEmbedding q).prev_f rfl)
        ((partialTotalFirstPageRowEmbedding q).next_f rfl)
  have hRow :
      HomologicalComplex.homologyMap (partialTotalFirstPageRowComplexMap φ q) p ≫
        (HomologicalComplex.homologyMapIso (L.partialTotalFirstPageRowComplexIsoOfShapes q) p).hom =
      (HomologicalComplex.homologyMapIso (K.partialTotalFirstPageRowComplexIsoOfShapes q) p).hom ≫
        HomologicalComplex.homologyMap (verticalHomologyComplexMapOfShapes φ q) p := by
    simpa only [HomologicalComplex.homologyMap_comp] using
      congrArg (fun f ↦ HomologicalComplex.homologyMap f p)
        (partialTotalFirstPageRowComplexIsoOfShapes_hom_naturality φ q)
  calc
    _ = eK.inv ≫ HomologicalComplex.homologyMap
          ((partialTotalSpectralSequenceMap φ).hom 1 (by omega)) (p, q) ≫
        (L.partialTotalFirstPageRowHomologyIso p q).inv ≫
        (HomologicalComplex.homologyMapIso (L.partialTotalFirstPageRowComplexIsoOfShapes q) p).hom := by
      simpa only [partialTotalSecondPageVerticalHorizontalHomologyIso, Iso.trans_hom,
        Iso.symm_hom, eK, eL, Category.assoc] using hSuccessorInv =≫
          ((L.partialTotalFirstPageRowHomologyIso p q).inv ≫
            (HomologicalComplex.homologyMapIso
              (L.partialTotalFirstPageRowComplexIsoOfShapes q) p).hom)
    _ = eK.inv ≫ (K.partialTotalFirstPageRowHomologyIso p q).inv ≫
        HomologicalComplex.homologyMap (partialTotalFirstPageRowComplexMap φ q) p ≫
        (HomologicalComplex.homologyMapIso (L.partialTotalFirstPageRowComplexIsoOfShapes q) p).hom := by
      simpa only [Category.assoc] using eK.inv ≫= (hRestriction =≫
        (HomologicalComplex.homologyMapIso (L.partialTotalFirstPageRowComplexIsoOfShapes q) p).hom)
    _ = _ := by
      simpa only [partialTotalSecondPageVerticalHorizontalHomologyIso, Iso.trans_hom,
        Iso.symm_hom, eK, Category.assoc] using
          (eK.inv ≫ (K.partialTotalFirstPageRowHomologyIso p q).inv) ≫= hRow

end HomologicalComplex₂
