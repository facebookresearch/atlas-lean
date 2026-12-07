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

import MathlibExt.Algebra.Homology.FilteredDGPairing.OneStepPageProduct
import MathlibExt.Algebra.Homology.FilteredDGPairing.StabilizedPageProduct
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
# Nonzero signed products on actual stabilized integral pages

Use the determinant `(ℤ/6)² ⊗ℤ (ℤ/6)² ⟶ ℤ/6`, with the two
input single cochain complexes in degree minus one and the output in
degree minus two. The reusable one-step constructors give the actual
filtered DG pairing and native page charts at weights one, one and two.

At every page `r≥1`, the native product reads out the determinant, with
basis values 1 and -1. The omitted-interval bounds are proved from the
actual one-step cochain diagrams. The endpoint comparison, comparisons
between widths two and three, and a nonidentity coefficient-doubling
map all use their native page components.
-/

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.Abelian.SpectralObject
open HomologicalComplex.DGCochainPairing
open scoped TensorProduct

namespace MathlibExtTest.IntegralStabilizedFilteredDGProducts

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
private abbrev hbotF := OneStep.obj_bot_isZero K 1
private abbrev hbotH := OneStep.obj_bot_isZero M 2
private abbrev X := ofMonicComplexDiagram F hF
private abbrev Y := ofMonicComplexDiagram H hH

private abbrev boundsF (r : ℤ) (hr : 1 ≤ r) : PageEndpointBounds X (-1) 1 r :=
  ⟨OneStep.lowerInterval_isZero K 1 0 (1 - r) (by omega),
    OneStep.upperInterval_isZero K 1 (-2) (1 + r - 1) (by omega)⟩
private abbrev boundsH (r : ℤ) (hr : 1 ≤ r) : PageEndpointBounds Y (-2) 2 r :=
  ⟨OneStep.lowerInterval_isZero M 2 (-1) (2 - r) (by omega),
    OneStep.upperInterval_isZero M 2 (-3) (2 + r - 1) (by omega)⟩

private abbrev inputClass (r : ℤ) (hr : 1 ≤ r) :=
  (HomologicalComplex.singleObjHomologySelfIso c (-1) A).inv ≫
    (OneStep.pageIso K 1 r hr (-1, 0) (-1) (by decide) (by decide)).inv
private abbrev outputDecode (r : ℤ) (hr : 1 ≤ r) :=
  (OneStep.pageIso M 2 r hr (-2, 0) (-2) (by decide) (by decide)).hom ≫
    (HomologicalComplex.singleObjHomologySelfIso c (-2) B).hom
private abbrev pageProduct (r : ℤ) (hr : 1 ≤ r) :=
  (D.intervalPairing hF hF hH).pagePairTo r hr (-1, 0) (-1, 0) (-2, 0) (by decide)
private abbrev pageReadout (r : ℤ) (hr : 1 ≤ r) :=
  (inputClass r hr ⊗ₘ inputClass r hr) ≫ pageProduct r hr ≫ outputDecode r hr

private lemma pageReadout_coordinate (r : ℤ) (hr : 1 ≤ r) : pageReadout r hr = determinant :=
  singlePairing_pageProduct A A B (-1) (-1) determinant 1 1 r hr
    (-1, 0) (-1, 0) (-2, 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private abbrev e₀ : V := fun i => if i = 0 then 1 else 0
private abbrev e₁ : V := fun i => if i = 1 then 1 else 0

example (r : ℤ) (hr : 1 ≤ r) : (pageReadout r hr).hom (e₀ ⊗ₜ[ℤ] e₁) = (1 : R) := by
  rw [pageReadout_coordinate]
  rfl

example (r : ℤ) (hr : 1 ≤ r) : (pageReadout r hr).hom (e₁ ⊗ₜ[ℤ] e₀) = (-1 : R) := by
  rw [pageReadout_coordinate]
  rfl

example (r : ℤ) (hr : 1 ≤ r) : (pageReadout r hr).hom (e₀ ⊗ₜ[ℤ] e₁) ≠ 0 ∧
    (pageReadout r hr).hom (e₁ ⊗ₜ[ℤ] e₀) ≠ 0 := by
  rw [pageReadout_coordinate]
  change (1 : R) ≠ 0 ∧ (-1 : R) ≠ 0
  decide

example (r : ℤ) (hr : 1 ≤ r) : (pageReadout r hr).hom (e₀ ⊗ₜ[ℤ] e₁) +
    (pageReadout r hr).hom (e₁ ⊗ₜ[ℤ] e₀) = 0 := by
  rw [pageReadout_coordinate]
  change (1 : R) + (-1 : R) = 0
  exact add_neg_cancel _

example (r : ℤ) (hr : 1 ≤ r) : (pageReadout r hr).hom (e₀ ⊗ₜ[ℤ] e₁) -
    (pageReadout r hr).hom (e₁ ⊗ₜ[ℤ] e₀) ≠ 0 := by
  rw [pageReadout_coordinate]
  change (1 : R) - (-1 : R) ≠ 0
  decide

private abbrev endpointProduct := D.nativeEndpointProduct hF hF hH hbotF hbotF hbotH
  0 1 0 1 1 2 (-1) (-1) (-2)
  (by decide) (by decide) (by decide) (by decide) (by decide) le_rfl (by decide)
private abbrev endpointChartF (r : ℤ) (hr : 1 ≤ r) :=
  X.pageEndpointIsoAt r hr (-1, 0) (-1) 1 (by decide) (by decide) (boundsF r hr).lower (boundsF r hr).upper
private abbrev endpointChartH (r : ℤ) (hr : 1 ≤ r) :=
  Y.pageEndpointIsoAt r hr (-2, 0) (-2) 2 (by decide) (by decide) (boundsH r hr).lower (boundsH r hr).upper

example (r : ℤ) (hr : 1 ≤ r) :
    ((endpointChartF r hr).hom ⊗ₘ (endpointChartF r hr).hom) ≫ endpointProduct =
      pageProduct r hr ≫ (endpointChartH r hr).hom :=
  D.nativePage_endpointProduct hF hF hH hbotF hbotF hbotH r hr
    (-1, 0) (-1, 0) (-2, 0) (by decide) (-1) (-1) (-2) 1 1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (boundsF r hr).lower (boundsF r hr).upper (boundsF r hr).lower (boundsF r hr).upper
    (boundsH r hr).lower (boundsH r hr).upper

private abbrev comparisonF := X.stabilizedPageIso 2 3 (by decide) (by decide)
  (-1, 0) (-1) 1 (by decide) (by decide) (boundsF 2 (by decide)) (boundsF 3 (by decide))
private abbrev comparisonH := Y.stabilizedPageIso 2 3 (by decide) (by decide)
  (-2, 0) (-2) 2 (by decide) (by decide) (boundsH 2 (by decide)) (boundsH 3 (by decide))

example : (comparisonF.hom ⊗ₘ comparisonF.hom) ≫ pageProduct 3 (by decide) =
    pageProduct 2 (by decide) ≫ comparisonH.hom :=
  D.nativePage_stabilizedProduct hF hF hH hbotF hbotF hbotH 2 3 (by decide) (by decide)
    (-1, 0) (-1, 0) (-2, 0) (by decide) (-1) (-1) (-2) 1 1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (boundsF 2 (by decide)) (boundsF 3 (by decide)) (boundsF 2 (by decide)) (boundsF 3 (by decide))
    (boundsH 2 (by decide)) (boundsH 3 (by decide))

private abbrev doubleA : A ⟶ A := 𝟙 A + 𝟙 A
private abbrev doubleB : B ⟶ B := 𝟙 B + 𝟙 B
private abbrev f := (HomologicalComplex.single C c (-1)).map doubleA
private abbrev g := (HomologicalComplex.single C c (-1)).map (𝟙 A)
private abbrev h := (HomologicalComplex.single C c (-2)).map doubleB
private abbrev φ := ofMonicComplexDiagramMap hF hF (OneStep.map f 1)
private abbrev ψ := ofMonicComplexDiagramMap hF hF (OneStep.map g 1)
private abbrev χ := ofMonicComplexDiagramMap hH hH (OneStep.map h 2)

private lemma original_coefficient_square : (doubleA ⊗ₘ 𝟙 A) ≫ determinant = determinant ≫ doubleB := by
  simp [doubleA, doubleB, MonoidalPreadditive.add_tensor, Preadditive.add_comp, Preadditive.comp_add]

private lemma inputClass_coefficient (r : ℤ) (hr : 1 ≤ r) :
    inputClass r hr ≫ (φ.spectralSequencePageMap skeletalPageCore r hr).f (-1, 0) =
      doubleA ≫ inputClass r hr := by
  dsimp only [inputClass]
  rw [Category.assoc, ← OneStep.pageIso_inv_coefficient,
    ← Category.assoc, HomologicalComplex.singleObjHomologySelfIso_inv_naturality, Category.assoc]

example (r : ℤ) (hr : 1 ≤ r) :
    ((φ.spectralSequencePageMap skeletalPageCore r hr).f (-1, 0) ⊗ₘ
      (ψ.spectralSequencePageMap skeletalPageCore r hr).f (-1, 0)) ≫ pageProduct r hr =
      pageProduct r hr ≫ (χ.spectralSequencePageMap skeletalPageCore r hr).f (-2, 0) := by
  have hc := singlePairing_compatible (-1) (-1) determinant determinant doubleA (𝟙 A) doubleB
    original_coefficient_square
  have hd := OneStep.ofPairing_compatible hc 1 1
  exact (hd.intervalPairing hF hF hH hF hF hH).pagePairTo r hr (-1, 0) (-1, 0) (-2, 0) (by decide)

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

example (r : ℤ) (hr : 1 ≤ r) :
    (φ.spectralSequencePageMap skeletalPageCore r hr).f (-1, 0) ≫
        (OneStep.pageIso K 1 r hr (-1, 0) (-1) (by decide) (by decide)).hom =
      (OneStep.pageIso K 1 r hr (-1, 0) (-1) (by decide) (by decide)).hom ≫
        HomologicalComplex.homologyMap f (-1) :=
  OneStep.pageIso_coefficient f 1 r hr (-1, 0) (-1) (by decide) (by decide)

end MathlibExtTest.IntegralStabilizedFilteredDGProducts
