/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomotopyCofiberFunctor.ExtendCompositionSquare
public import MathlibExtTest.Algebra.Homology.HomotopyCofiberEvenEmbedding

/-!
# Nonzero initial homology through two shape embeddings

The embeddings n ↦ 2n and n ↦ 2n carry step-one nonnegative cochains
through step-two cochains to step-four cochains. Both images are closed
under incoming and outgoing edges. The native cofiber functor's actual
map sends the same degree-zero unit to 2 in ZMod 4 through the direct
composite comparison and through the successive comparisons.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits
open HomologicalComplex HomologicalComplex.homotopyCofiber
open HomotopyCofiberBoundaryIndices HomotopyCofiberEvenEmbedding

namespace HomotopyCofiberDoubleEvenEmbedding

abbrev finalShape := ComplexShape.up' (4 : ℕ)

def secondEmbedding : HomotopyCofiberEvenEmbedding.targetShape.Embedding finalShape :=
  ComplexShape.Embedding.mk' _ _ (fun n : ℕ => 2 * n)
    (by intro i j h; omega)
    (by intro i j; dsimp [HomotopyCofiberEvenEmbedding.targetShape, finalShape,
      ComplexShape.up']; omega)

instance : secondEmbedding.IsRelIff := by
  dsimp [secondEmbedding]
  infer_instance

instance : secondEmbedding.IsTruncGE where
  mem_next {j k} h := by
    refine ⟨j + 2, ?_⟩
    change 2 * j + 4 = k at h
    change 2 * (j + 2) = k
    omega

instance : secondEmbedding.IsTruncLE where
  mem_prev {i j} h := by
    refine ⟨j - 2, ?_⟩
    change i + 4 = 2 * j at h
    change 2 * (j - 2) = i
    omega

abbrev compositeEmbedding := evenEmbedding.comp secondEmbedding
abbrev doubleArrow := HomologicalComplex.extendMap (HomologicalComplex.extendMap φ evenEmbedding)
  secondEmbedding
abbrev compositeArrow := HomologicalComplex.extendMap φ compositeEmbedding
abbrev doubleK := homotopyCofiber doubleArrow
abbrev compositeK := homotopyCofiber compositeArrow

def doubleMap : doubleK ⟶ doubleK :=
  (homotopyCofiberFunctorAnyShape (C := ModuleCat R) (c := finalShape)).map
    ((secondEmbedding.extendFunctor (ModuleCat R)).mapArrow.map
      ((evenEmbedding.extendFunctor (ModuleCat R)).mapArrow.map
        (SingleFixture.square sourceShape 0)))

def compositeMap : compositeK ⟶ compositeK :=
  (homotopyCofiberFunctorAnyShape (C := ModuleCat R) (c := finalShape)).map
    ((compositeEmbedding.extendFunctor (ModuleCat R)).mapArrow.map
      (SingleFixture.square sourceShape 0))

def cofiberComparison : doubleK ≅ compositeK :=
  (homotopyCofiberFunctorAnyShape (C := ModuleCat R) (c := finalShape)).mapIso
    (extendCompArrowIso evenEmbedding secondEmbedding φ)

def compositeDetector : compositeK.homology 0 ≅ A :=
  (HomologicalComplex.homologyFunctor (ModuleCat R) finalShape 0).mapIso
      (extendIso φ compositeEmbedding) ≪≫
    sourceK.extendHomologyIso compositeEmbedding (j := 0) rfl ≪≫ sourceDetector

def doubleDetector : doubleK.homology 0 ≅ A :=
  (HomologicalComplex.homologyFunctor (ModuleCat R) finalShape 0).mapIso cofiberComparison ≪≫
    compositeDetector

def successiveDetector : doubleK.homology 0 ≅ A :=
  (HomologicalComplex.homologyFunctor (ModuleCat R) finalShape 0).mapIso
      (extendIso (HomologicalComplex.extendMap φ evenEmbedding) secondEmbedding ≪≫
        (secondEmbedding.extendFunctor (ModuleCat R)).mapIso (extendIso φ evenEmbedding) ≪≫
        HomologicalComplex.extendCompIso sourceK evenEmbedding secondEmbedding) ≪≫
    sourceK.extendHomologyIso compositeEmbedding (j := 0) rfl ≪≫ sourceDetector

/-- Both detectors use the same native homology chart after the two actual
cofiber comparison paths, and the canonical composition law identifies them. -/
theorem detectors_agree : doubleDetector.hom = successiveDetector.hom := by
  change HomologicalComplex.homologyMap
      (mapArrowHomAnyShape (extendCompArrowIso evenEmbedding secondEmbedding φ).hom) 0 ≫
      HomologicalComplex.homologyMap (extendIso φ compositeEmbedding).hom 0 ≫
      (sourceK.extendHomologyIso compositeEmbedding (j := 0) rfl).hom ≫ sourceDetector.hom =
    HomologicalComplex.homologyMap
      ((extendIso (HomologicalComplex.extendMap φ evenEmbedding) secondEmbedding).hom ≫
        HomologicalComplex.extendMap (extendIso φ evenEmbedding).hom secondEmbedding ≫
        (HomologicalComplex.extendCompIso sourceK evenEmbedding secondEmbedding).hom) 0 ≫
      (sourceK.extendHomologyIso compositeEmbedding (j := 0) rfl).hom ≫ sourceDetector.hom
  have hc := extendIso_comp_anyShape evenEmbedding secondEmbedding φ
  simpa only [HomologicalComplex.homologyMap_comp, Category.assoc] using congrArg
    (fun f => HomologicalComplex.homologyMap f 0 ≫
      (sourceK.extendHomologyIso compositeEmbedding (j := 0) rfl).hom ≫ sourceDetector.hom) hc

theorem compositeMap_detector :
    HomologicalComplex.homologyMap compositeMap 0 ≫ compositeDetector.hom =
      compositeDetector.hom ≫ twice := by
  have hc := extendIso_naturality_anyShape compositeEmbedding (SingleFixture.square sourceShape 0)
  have hn : HomologicalComplex.homologyMap compositeMap 0 ≫
        HomologicalComplex.homologyMap (extendIso φ compositeEmbedding).hom 0 =
      HomologicalComplex.homologyMap (extendIso φ compositeEmbedding).hom 0 ≫
        HomologicalComplex.homologyMap (HomologicalComplex.extendMap sourceMap compositeEmbedding) 0 := by
    simpa only [compositeMap, sourceMap, HomologicalComplex.homotopyCofiberFunctorAnyShape_map,
      HomologicalComplex.homologyMap_comp] using
        congrArg (fun f => HomologicalComplex.homologyMap f 0) hc
  have he := HomologicalComplex.extendHomologyIso_hom_naturality
    (φ := sourceMap) (e := compositeEmbedding) (hj' := rfl)
  change HomologicalComplex.homologyMap compositeMap 0 ≫
      HomologicalComplex.homologyMap (extendIso φ compositeEmbedding).hom 0 ≫
      (sourceK.extendHomologyIso compositeEmbedding (j := 0) rfl).hom ≫ sourceDetector.hom =
    HomologicalComplex.homologyMap (extendIso φ compositeEmbedding).hom 0 ≫
      (sourceK.extendHomologyIso compositeEmbedding (j := 0) rfl).hom ≫ sourceDetector.hom ≫ twice
  rw [reassoc_of% hn, reassoc_of% he, sourceMap_detector]

theorem doubleMap_detector :
    HomologicalComplex.homologyMap doubleMap 0 ≫ doubleDetector.hom =
      doubleDetector.hom ≫ twice := by
  have hc := extendCompArrowIso_naturality_anyShape evenEmbedding secondEmbedding
    (SingleFixture.square sourceShape 0)
  have hn : HomologicalComplex.homologyMap doubleMap 0 ≫
        HomologicalComplex.homologyMap cofiberComparison.hom 0 =
      HomologicalComplex.homologyMap cofiberComparison.hom 0 ≫
        HomologicalComplex.homologyMap compositeMap 0 := by
    simpa only [doubleMap, compositeMap, cofiberComparison, Functor.mapIso_hom,
      HomologicalComplex.homotopyCofiberFunctorAnyShape_map,
      HomologicalComplex.homologyMap_comp] using
        congrArg (fun f => HomologicalComplex.homologyMap f 0) hc
  change HomologicalComplex.homologyMap doubleMap 0 ≫
      HomologicalComplex.homologyMap cofiberComparison.hom 0 ≫ compositeDetector.hom =
    HomologicalComplex.homologyMap cofiberComparison.hom 0 ≫ compositeDetector.hom ≫ twice
  rw [reassoc_of% hn, compositeMap_detector]

def classOne : doubleK.homology 0 := doubleDetector.inv (1 : R)

theorem mapped_unit_readout :
    doubleDetector.hom (HomologicalComplex.homologyMap doubleMap 0 classOne) = (2 : R) := by
  have hm : doubleDetector.inv ≫ HomologicalComplex.homologyMap doubleMap 0 ≫ doubleDetector.hom = twice := by
    rw [doubleMap_detector]
    simp
  have hv := congrArg (fun f : A ⟶ A => f (1 : R)) hm
  simpa [classOne, twice] using hv

theorem successive_path_unit_readout :
    successiveDetector.hom (HomologicalComplex.homologyMap doubleMap 0 classOne) = (2 : R) := by
  rw [← detectors_agree]
  exact mapped_unit_readout

example : HomologicalComplex.homologyMap doubleMap 0 classOne ≠ 0 := by
  intro hz
  have hv := mapped_unit_readout
  rw [hz] at hv
  have h20 : (2 : R) = 0 := hv.symm.trans (by simp)
  exact (by decide : (2 : R) ≠ 0) h20

example : ¬ ∃ i, finalShape.Rel i 0 := by
  rintro ⟨i, hi⟩
  change i + 4 = 0 at hi
  omega

end HomotopyCofiberDoubleEvenEmbedding
