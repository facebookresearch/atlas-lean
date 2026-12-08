/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomotopyCofiberFunctor.Extend
public import Mathlib.Algebra.Homology.Embedding.ExtendHomology
public import MathlibExtTest.Algebra.Homology.HomotopyCofiberBoundaryIndices

/-!
# Nonzero cofiber functoriality on the even-index embedding

The nonnegative cochain shape embeds into the step-two nonnegative
shape by n ↦ 2n. Its image is both incoming- and outgoing-closed, while
neither shape has a predecessor at zero. The canonical cofiber extension
isomorphism nevertheless transports the actual arrow-functor action:
the degree-zero homology unit maps to2 in ZMod4. The closure conditions
are proved from the actual two-step index relation.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits
open HomologicalComplex HomologicalComplex.homotopyCofiber
open HomotopyCofiberBoundaryIndices

namespace HomotopyCofiberEvenEmbedding

abbrev sourceShape := ComplexShape.up ℕ
abbrev targetShape := ComplexShape.up' (2 : ℕ)

def evenEmbedding : sourceShape.Embedding targetShape :=
  ComplexShape.Embedding.mk' _ _ (fun n : ℕ => 2 * n)
    (by intro i j h; omega)
    (by intro i j; dsimp [sourceShape, targetShape, ComplexShape.up, ComplexShape.up']; omega)

instance : evenEmbedding.IsRelIff := by
  dsimp [evenEmbedding]
  infer_instance

instance : evenEmbedding.IsTruncGE where
  mem_next {j k} h := by
    refine ⟨j + 1, ?_⟩
    change 2 * j + 2 = k at h
    change 2 * (j + 1) = k
    omega

instance : evenEmbedding.IsTruncLE where
  mem_prev {i j} h := by
    refine ⟨j - 1, ?_⟩
    change i + 2 = 2 * j at h
    change 2 * (j - 1) = i
    omega

abbrev X := SingleFixture.X sourceShape 0
abbrev φ : X ⟶ X := 𝟙 X
abbrev sourceK := homotopyCofiber φ
abbrev ambientK := homotopyCofiber (HomologicalComplex.extendMap φ evenEmbedding)
abbrev sourceMap : sourceK ⟶ sourceK := SingleFixture.mapped sourceShape 0

def ambientMap : ambientK ⟶ ambientK :=
  (homotopyCofiberFunctorAnyShape (C := ModuleCat R) (c := targetShape)).map
    ((evenEmbedding.extendFunctor (ModuleCat R)).mapArrow.map (SingleFixture.square sourceShape 0))

abbrev sourceDetector : sourceK.homology 0 ≅ A :=
  SingleFixture.detectorIso sourceShape 0 initialNextZero

/-- The detector uses the SAME native cofiber extension comparison and
the native homology-of-extension isomorphism. -/
def ambientDetector : ambientK.homology 0 ≅ A :=
  (HomologicalComplex.homologyFunctor (ModuleCat R) targetShape 0).mapIso
      (extendIso φ evenEmbedding) ≪≫
    sourceK.extendHomologyIso evenEmbedding (j := 0) rfl ≪≫ sourceDetector

theorem sourceMap_detector :
    HomologicalComplex.homologyMap sourceMap 0 ≫ sourceDetector.hom = sourceDetector.hom ≫ twice := by
  apply (cancel_epi sourceDetector.inv).1
  rw [Iso.inv_hom_id_assoc]
  exact SingleFixture.detector_mapped sourceShape 0 initialNextZero

theorem ambientMap_detector :
    HomologicalComplex.homologyMap ambientMap 0 ≫ ambientDetector.hom =
      ambientDetector.hom ≫ twice := by
  have hchain := extendIso_naturality_anyShape evenEmbedding (SingleFixture.square sourceShape 0)
  have hn : HomologicalComplex.homologyMap ambientMap 0 ≫
      HomologicalComplex.homologyMap (extendIso φ evenEmbedding).hom 0 =
    HomologicalComplex.homologyMap (extendIso φ evenEmbedding).hom 0 ≫
      HomologicalComplex.homologyMap (HomologicalComplex.extendMap sourceMap evenEmbedding) 0 := by
    simpa only [ambientMap, sourceMap, HomologicalComplex.homotopyCofiberFunctorAnyShape_map,
      HomologicalComplex.homologyMap_comp] using
      congrArg (fun f => HomologicalComplex.homologyMap f 0) hchain
  have he : HomologicalComplex.homologyMap (HomologicalComplex.extendMap sourceMap evenEmbedding) 0 ≫
      (sourceK.extendHomologyIso evenEmbedding (j := 0) rfl).hom =
    (sourceK.extendHomologyIso evenEmbedding (j := 0) rfl).hom ≫
      HomologicalComplex.homologyMap sourceMap 0 :=
    HomologicalComplex.extendHomologyIso_hom_naturality (φ := sourceMap)
      (e := evenEmbedding) (hj' := rfl)
  change HomologicalComplex.homologyMap ambientMap 0 ≫
      HomologicalComplex.homologyMap (extendIso φ evenEmbedding).hom 0 ≫
      (sourceK.extendHomologyIso evenEmbedding (j := 0) rfl).hom ≫ sourceDetector.hom =
    HomologicalComplex.homologyMap (extendIso φ evenEmbedding).hom 0 ≫
      (sourceK.extendHomologyIso evenEmbedding (j := 0) rfl).hom ≫ sourceDetector.hom ≫ twice
  rw [reassoc_of% hn, reassoc_of% he, sourceMap_detector]

def ambientClassOne : ambientK.homology 0 := ambientDetector.inv (1 : R)

theorem ambientClassOne_mapped_readout :
    ambientDetector.hom (HomologicalComplex.homologyMap ambientMap 0 ambientClassOne) = (2 : R) := by
  have hm : ambientDetector.inv ≫ HomologicalComplex.homologyMap ambientMap 0 ≫ ambientDetector.hom = twice := by
    rw [ambientMap_detector]
    simp
  have hv := congrArg (fun f : A ⟶ A => f (1 : R)) hm
  simpa [ambientClassOne, twice] using hv

example : HomologicalComplex.homologyMap ambientMap 0 ambientClassOne ≠ 0 := by
  intro hz
  have hv := ambientClassOne_mapped_readout
  rw [hz] at hv
  have h20 : (2 : R) = 0 := hv.symm.trans (by simp)
  exact (by decide : (2 : R) ≠ 0) h20

example : ¬ ∃ i, sourceShape.Rel i 0 := by
  rintro ⟨i, hi⟩
  exact Nat.succ_ne_zero i hi

example : ¬ ∃ i, targetShape.Rel i 0 := by
  rintro ⟨i, hi⟩
  change i + 2 = 0 at hi
  omega

end HomotopyCofiberEvenEmbedding
