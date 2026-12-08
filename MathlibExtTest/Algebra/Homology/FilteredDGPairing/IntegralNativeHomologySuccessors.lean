/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/

module

import MathlibExt.Algebra.Homology.FilteredDGPairing.OneStepNativeSuccessor
import MathlibExt.Algebra.Homology.FilteredDGPairing.NativeSuccessorProducts
import MathlibExt.Algebra.Homology.FilteredDGPairing.NativeChainProducts
import MathlibExt.Algebra.Homology.SpectralObject.StabilizedPageDifferentials
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
# Nonzero signed integral products through actual native homology successors

The determinant pairing of two copies of `(ℤ/6)²` in cochain degree
minus one has output `ℤ/6` in degree minus two. Native one-step diagrams
at weights one, one and two earn every current/next endpoint bound.

The actual native cycle inverse, class projection and spectral-sequence
homology successor preserve the original cohomology classes. Their
products have basis values 1 and -1, both nonzero. Finite native
successor composites and an original coefficient-doubling map satisfy
the corresponding actual native equations.
-/

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.Abelian.SpectralObject
open HomologicalComplex.DGCochainPairing
open scoped TensorProduct

namespace MathlibExtTest.IntegralNativeDGSuccessors

private abbrev R := ZMod 6
private abbrev V := Fin 2 → R
private abbrev C := ModuleCat.{0} ℤ
private abbrev A : C := ModuleCat.of ℤ V
private abbrev B : C := ModuleCat.of ℤ R
private abbrev c := ComplexShape.up ℤ

private def determinantBilinear : V →ₗ[ℤ] V →ₗ[ℤ] R :=
  LinearMap.mk₂ ℤ (fun x y => x 0 * y 1 - x 1 * y 0)
    (by intro x x' y; simp only [Pi.add_apply]; ring)
    (by intro r x y; simp only [Pi.smul_apply, smul_mul_assoc, smul_sub])
    (by intro x y y'; simp only [Pi.add_apply]; ring)
    (by intro r x y; simp only [Pi.smul_apply, mul_smul_comm, smul_sub])

private abbrev determinant : A ⊗ A ⟶ B := ModuleCat.ofHom (TensorProduct.lift determinantBilinear)
private abbrev K := (HomologicalComplex.single C c (-1)).obj A
private abbrev M := (HomologicalComplex.single C c (-2)).obj B
private abbrev P := singlePairing A A B (-1) (-1) determinant
private abbrev F := OneStep.diagram K 1
private abbrev H := OneStep.diagram M 2
private abbrev D := OneStep.ofPairing P 1 1
private abbrev hF {i j : EInt} (f : i ⟶ j) := OneStep.map_mono K 1 f
private abbrev hH {i j : EInt} (f : i ⟶ j) := OneStep.map_mono M 2 f
private abbrev X := ofMonicComplexDiagram F hF
private abbrev Y := ofMonicComplexDiagram H hH
private abbrev boundsF (r : ℤ) (hr : 1 ≤ r) := OneStep.endpointPageBounds K 1 r hr (-1, 0) (by decide)
private abbrev boundsH (r : ℤ) (hr : 1 ≤ r) := OneStep.endpointPageBounds M 2 r hr (-2, 0) (by decide)
private abbrev successorF (r : ℤ) (hr : 1 ≤ r) :=
  X.nativeSuccessorIso r hr (-1, 0) (boundsF r hr) (boundsF (r + 1) (by omega))
private abbrev successorH (r : ℤ) (hr : 1 ≤ r) :=
  Y.nativeSuccessorIso r hr (-2, 0) (boundsH r hr) (boundsH (r + 1) (by omega))
private abbrev chainF (r : ℤ) (hr : 1 ≤ r) (N : ℕ) :=
  X.nativeSuccessorChainIso r hr (-1, 0) N (fun j hj => boundsF (r + (j : ℤ)) (by omega))
private abbrev chainH (r : ℤ) (hr : 1 ≤ r) (N : ℕ) :=
  Y.nativeSuccessorChainIso r hr (-2, 0) N (fun j hj => boundsH (r + (j : ℤ)) (by omega))

private abbrev inputClass (r : ℤ) (hr : 1 ≤ r) :=
  (HomologicalComplex.singleObjHomologySelfIso c (-1) A).inv ≫
    (OneStep.pageIso K 1 r hr (-1, 0) (-1) (by decide) (by decide)).inv
private abbrev outputDecode (r : ℤ) (hr : 1 ≤ r) :=
  (OneStep.pageIso M 2 r hr (-2, 0) (-2) (by decide) (by decide)).hom ≫
    (HomologicalComplex.singleObjHomologySelfIso c (-2) B).hom
private abbrev pageProduct (r : ℤ) (hr : 1 ≤ r) :=
  (D.intervalPairing hF hF hH).pagePairTo r hr (-1, 0) (-1, 0) (-2, 0) (by decide)

private lemma inputClass_successor (r : ℤ) (hr : 1 ≤ r) :
    inputClass r hr ≫ (successorF r hr).hom = inputClass (r + 1) (by omega) := by
  dsimp only [inputClass, successorF]
  rw [Category.assoc, OneStep.pageIso_inv_nativeSuccessor]

private lemma inputClass_chain (r : ℤ) (hr : 1 ≤ r) (N : ℕ) :
    inputClass r hr ≫ (chainF r hr N).hom = inputClass (r + (N : ℤ)) (by omega) := by
  dsimp only [inputClass, chainF]
  rw [Category.assoc, OneStep.pageIso_inv_nativeChain]

private abbrev successorReadout (r : ℤ) (hr : 1 ≤ r) :=
  ((inputClass r hr ≫ (successorF r hr).hom) ⊗ₘ (inputClass r hr ≫ (successorF r hr).hom)) ≫
    pageProduct (r + 1) (by omega) ≫ outputDecode (r + 1) (by omega)
private abbrev chainReadout (r : ℤ) (hr : 1 ≤ r) (N : ℕ) :=
  ((inputClass r hr ≫ (chainF r hr N).hom) ⊗ₘ (inputClass r hr ≫ (chainF r hr N).hom)) ≫
    pageProduct (r + (N : ℤ)) (by omega) ≫ outputDecode (r + (N : ℤ)) (by omega)

private lemma successorReadout_coordinate (r : ℤ) (hr : 1 ≤ r) : successorReadout r hr = determinant := by
  simp only [successorReadout, inputClass_successor]
  exact singlePairing_pageProduct A A B (-1) (-1) determinant 1 1 (r + 1) (by omega)
    (-1, 0) (-1, 0) (-2, 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private lemma chainReadout_coordinate (r : ℤ) (hr : 1 ≤ r) (N : ℕ) : chainReadout r hr N = determinant := by
  simp only [chainReadout, inputClass_chain]
  exact singlePairing_pageProduct A A B (-1) (-1) determinant 1 1 (r + (N : ℤ)) (by omega)
    (-1, 0) (-1, 0) (-2, 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private abbrev e₀ : V := fun i => if i = 0 then 1 else 0
private abbrev e₁ : V := fun i => if i = 1 then 1 else 0

example (r : ℤ) (hr : 1 ≤ r) :
    ((X.skeletalSpectralSequence).page r).iCycles (-1, 0) ≫ (successorF r hr).hom =
      ((X.skeletalSpectralSequence).page r).homologyπ (-1, 0) ≫
        ((X.skeletalSpectralSequence).iso r (r + 1) (-1, 0) rfl hr).hom :=
  X.iCycles_nativeSuccessorIso r hr (-1, 0) (boundsF r hr) (boundsF (r + 1) (by omega))

example (r : ℤ) (hr : 1 ≤ r) :
    successorF r hr = X.stabilizedPageIso r (r + 1) hr (by omega) (-1, 0) (-1) 1
      (by decide) (by decide) (boundsF r hr) (boundsF (r + 1) (by omega)) :=
  X.nativeSuccessorIso_eq_stabilizedPageIso r hr (-1, 0) (boundsF r hr) (boundsF (r + 1) (by omega))

example (r : ℤ) (hr : 1 ≤ r) :
    ((X.skeletalSpectralSequence).page r).d (-1, 0) ((-1, 0) + (r, 1 - r)) = 0 :=
  X.page_d_outgoing_eq_zero r hr (-1, 0) (boundsF r hr) (boundsF (r + 1) (by omega)) _

example (r : ℤ) (hr : 1 ≤ r) :
    ((X.skeletalSpectralSequence).page r).d ((-1, 0) - (r, 1 - r)) (-1, 0) = 0 :=
  X.page_d_incoming_eq_zero r hr (-1, 0) (boundsF r hr) (boundsF (r + 1) (by omega)) _

example (r : ℤ) (hr : 1 ≤ r) : (successorReadout r hr).hom (e₀ ⊗ₜ[ℤ] e₁) = (1 : R) := by
  rw [successorReadout_coordinate]
  rfl

example (r : ℤ) (hr : 1 ≤ r) : (successorReadout r hr).hom (e₁ ⊗ₜ[ℤ] e₀) = (-1 : R) := by
  rw [successorReadout_coordinate]
  rfl

example (r : ℤ) (hr : 1 ≤ r) : (successorReadout r hr).hom (e₀ ⊗ₜ[ℤ] e₁) ≠ 0 ∧
    (successorReadout r hr).hom (e₁ ⊗ₜ[ℤ] e₀) ≠ 0 := by
  rw [successorReadout_coordinate]
  change (1 : R) ≠ 0 ∧ (-1 : R) ≠ 0
  decide

example (r : ℤ) (hr : 1 ≤ r) : (successorReadout r hr).hom (e₀ ⊗ₜ[ℤ] e₁) -
    (successorReadout r hr).hom (e₁ ⊗ₜ[ℤ] e₀) ≠ 0 := by
  rw [successorReadout_coordinate]
  change (1 : R) - (-1 : R) ≠ 0
  decide

example (r : ℤ) (hr : 1 ≤ r) :
    ((successorF r hr).hom ⊗ₘ (successorF r hr).hom) ≫ pageProduct (r + 1) (by omega) =
      pageProduct r hr ≫ (successorH r hr).hom :=
  (D.intervalPairing hF hF hH).pagePair_nativeSuccessor r hr (-1, 0) (-1, 0)
    (boundsF r hr) (boundsF (r + 1) (by omega)) (boundsF r hr) (boundsF (r + 1) (by omega))
    (boundsH r hr) (boundsH (r + 1) (by omega))

example (N : ℕ) : ((chainF 1 (by decide) N).hom ⊗ₘ (chainF 1 (by decide) N).hom) ≫
      pageProduct (1 + (N : ℤ)) (by omega) =
    pageProduct 1 (by decide) ≫ (chainH 1 (by decide) N).hom :=
  D.nativePage_nativeChainProduct hF hF hH (OneStep.obj_bot_isZero K 1) (OneStep.obj_bot_isZero K 1)
    (OneStep.obj_bot_isZero M 2) 1 (by decide) (-1, 0) (-1, 0) N
    (fun j hj => boundsF (1 + (j : ℤ)) (by omega))
    (fun j hj => boundsF (1 + (j : ℤ)) (by omega))
    (fun j hj => boundsH (1 + (j : ℤ)) (by omega))

example (N : ℕ) : (chainReadout 1 (by decide) N).hom (e₀ ⊗ₜ[ℤ] e₁) = (1 : R) := by
  rw [chainReadout_coordinate]
  rfl

private abbrev doubleA : A ⟶ A := 𝟙 A + 𝟙 A
private abbrev f := (HomologicalComplex.single C c (-1)).map doubleA
private abbrev φ := ofMonicComplexDiagramMap hF hF (OneStep.map f 1)

private lemma inputClass_coefficient (r : ℤ) (hr : 1 ≤ r) :
    inputClass r hr ≫ (φ.spectralSequencePageMap skeletalPageCore r hr).f (-1, 0) =
      doubleA ≫ inputClass r hr := by
  dsimp only [inputClass]
  rw [Category.assoc, ← OneStep.pageIso_inv_coefficient,
    ← Category.assoc, HomologicalComplex.singleObjHomologySelfIso_inv_naturality, Category.assoc]

example (r : ℤ) (hr : 1 ≤ r) :
    (φ.spectralSequencePageMap skeletalPageCore r hr).f (-1, 0) ≫ (successorF r hr).hom =
      (successorF r hr).hom ≫
        (φ.spectralSequencePageMap skeletalPageCore (r + 1) (by omega)).f (-1, 0) :=
  φ.nativeSuccessorIso_naturality r hr (-1, 0)
    (boundsF r hr) (boundsF (r + 1) (by omega)) (boundsF r hr) (boundsF (r + 1) (by omega))

example (r : ℤ) (hr : 1 ≤ r) : (φ.spectralSequencePageMap skeletalPageCore r hr).f (-1, 0) ≠ 𝟙 _ := by
  intro he
  letI : Mono (inputClass r hr) := by dsimp only [inputClass]; infer_instance
  have hc := inputClass_coefficient r hr
  rw [he, Category.comp_id] at hc
  have hd : doubleA = 𝟙 A := (cancel_mono (inputClass r hr)).1 (by
    simpa only [Category.id_comp] using hc.symm)
  have hv := congrArg (fun z : A ⟶ A => (z.hom e₀) 0) hd
  change (1 : R) + 1 = 1 at hv
  exact (by decide : (1 : R) + 1 ≠ 1) hv

end MathlibExtTest.IntegralNativeDGSuccessors
