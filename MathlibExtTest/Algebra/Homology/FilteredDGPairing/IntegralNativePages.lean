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

public import MathlibExt.Algebra.Homology.FilteredDGPairing.PageEdges
public import MathlibExt.Algebra.Homology.FilteredDGPairing.RelativeCohomology
import all MathlibExtTest.Algebra.Homology.SpectralObject.IntegralFilteredKoszulProduct

/-!
# A nonzero signed product on native filtered pages

The existing integral filtered model has `ℤ/6` in degrees `-1,0`,
differential multiplication by two, and the exterior square of its odd
generator equal to zero. Its filtration places the unit at cut zero and
the odd generator at cut one. This file uses that same DG multiplication
and its proved filtration equations.

The new DG-component assembly induces the native first-page products.
The odd class has bidegree `(-1,0)` and total cochain degree `-1`.
Both terms of its product differential are the nonzero class `2ε`.
The Koszul coefficient `(-1)^(-1)=-1` cancels them. Replacing that
coefficient by `+1` gives `4ε`, which is nonzero on the same native page.

The coefficient map which doubles each filtration piece is a concrete
nonidentity map. The three-map product square for doubling the first
input and the output follows from the original bilinear DG maps.
The full integral model and its former clients are imported unchanged.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped TensorProduct
open HomologicalComplex.DGCochainPairing
open CategoryTheory.Abelian.SpectralObject
open CategoryTheory.Abelian.SpectralObject.PairingEdges
open MathlibExtTest.IntegralFilteredKoszulProduct

namespace MathlibExtTest.FilteredDGPairing.IntegralNativePages

private def filtered : Filtered F F F := Filtered.ofTensorMap μ filtration_multiplication

private abbrev product := filtered.intervalPairing
  (fun f => filtration_mono f) (fun f => filtration_mono f) (fun f => filtration_mono f)

private abbrev oddIndex : ℤ × ℤ := (-1, 0)
private abbrev unitIndex : ℤ × ℤ := (0, 0)
private abbrev squareIndex : ℤ × ℤ := (-2, 0)

private abbrev oddChart := firstPageIntervalIsoAt X oddIndex (-1) 1 rfl rfl
private abbrev unitChart := firstPageIntervalIsoAt X unitIndex 0 0 rfl rfl

private abbrev oddPage : A ⟶ ((X.skeletalSpectralSequence).page 1).X oddIndex :=
  qClass ≫ intervalToPageAt X 1 (by omega) oddIndex (-1) 1 rfl rfl

private abbrev unitPage : A ⟶ ((X.skeletalSpectralSequence).page 1).X unitIndex :=
  uClass ≫ intervalToPageAt X 1 (by omega) unitIndex 0 0 rfl rfl

private theorem oddPage_decode : oddPage ≫ oddChart.hom = qClass := by
  simp only [oddPage, oddChart, intervalToPageAt_first, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

private theorem unitPage_decode : unitPage ≫ unitChart.hom = uClass := by
  simp only [unitPage, unitChart, intervalToPageAt_first, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

private theorem oddPage_two_nonzero : oddPage.hom (2 : R) ≠ 0 := by
  intro hz
  have hv := congrArg (fun f : A ⟶ Q.homology (-1) => f.hom (2 : R)) oddPage_decode
  change oddChart.hom.hom (oddPage.hom (2 : R)) = qClass.hom (2 : R) at hv
  rw [hz, map_zero] at hv
  exact class_two_nonzero hv.symm

private theorem oddPage_four_nonzero : oddPage.hom (4 : R) ≠ 0 := by
  intro hz
  have hv := congrArg (fun f : A ⟶ Q.homology (-1) => f.hom (4 : R)) oddPage_decode
  change oddChart.hom.hom (oddPage.hom (4 : R)) = qClass.hom (4 : R) at hv
  rw [hz, map_zero] at hv
  exact class_four_nonzero hv.symm

private abbrev d₁ : ((X.skeletalSpectralSequence).page 1).X oddIndex ⟶
    ((X.skeletalSpectralSequence).page 1).X unitIndex :=
  ((X.skeletalSpectralSequence).page 1).d oddIndex unitIndex

private theorem oddPage_boundary : oddPage ≫ d₁ = doubleA ≫ unitPage := by
  dsimp only [oddPage, d₁, unitPage]
  rw [Category.assoc, intervalToPageAt_first_d X oddIndex (-1) 1 rfl rfl,
    ← Category.assoc, boundary_class]
  rfl

private abbrev oddUnitProduct := product.pagePairTo 1 (by omega)
  oddIndex unitIndex oddIndex rfl
private abbrev unitOddProduct := product.pagePairTo 1 (by omega)
  unitIndex oddIndex oddIndex rfl

private theorem relative_odd_unit :
    (filtered.relativePairing (fun f => filtration_mono f)
      0 1 (-1) 0 0 1 (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)).homologyProductAt (-1) 0 (-1) rfl = p10 := by
  rw [Filtered.relativePairing_homologyProductAt]
  have hμ : filtered.toTensorMap = μ :=
    Filtered.ofTensorMap_toTensorMap μ filtration_multiplication
  rw [hμ]
  rfl

private theorem relative_unit_odd :
    (filtered.relativePairing (fun f => filtration_mono f)
      (-1) 0 0 1 0 1 (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)).homologyProductAt 0 (-1) (-1) rfl = p01 := by
  rw [Filtered.relativePairing_homologyProductAt]
  have hμ : filtered.toTensorMap = μ :=
    Filtered.ofTensorMap_toTensorMap μ filtration_multiplication
  rw [hμ]
  rfl

private theorem oddPage_unitPage : (oddPage ⊗ₘ unitPage) ≫ oddUnitProduct =
    multiplication10 ≫ oddPage := by
  dsimp only [oddPage, unitPage, oddUnitProduct, product]
  rw [← tensorHom_comp_tensorHom_assoc,
    filtered.nativePage_relativeProduct
      (fun f => filtration_mono f) (fun f => filtration_mono f) (fun f => filtration_mono f)
      1 (by omega) oddIndex unitIndex oddIndex rfl
      (-1) 0 (-1) 1 0 1 rfl rfl rfl rfl rfl rfl rfl rfl,
    relative_odd_unit, ← Category.assoc, pair_odd_unit, Category.assoc]

private theorem unitPage_oddPage : (unitPage ⊗ₘ oddPage) ≫ unitOddProduct =
    multiplication01 ≫ oddPage := by
  dsimp only [oddPage, unitPage, unitOddProduct, product]
  rw [← tensorHom_comp_tensorHom_assoc,
    filtered.nativePage_relativeProduct
      (fun f => filtration_mono f) (fun f => filtration_mono f) (fun f => filtration_mono f)
      1 (by omega) unitIndex oddIndex oddIndex rfl
      0 (-1) (-1) 0 1 1 rfl rfl rfl rfl rfl rfl rfl rfl,
    relative_unit_odd, ← Category.assoc, pair_unit_odd, Category.assoc]

private abbrev leftNativeTerm : A ⊗ A ⟶ ((X.skeletalSpectralSequence).page 1).X oddIndex :=
  ((oddPage ≫ d₁) ⊗ₘ oddPage) ≫ unitOddProduct

private abbrev rightNativeTerm : A ⊗ A ⟶ ((X.skeletalSpectralSequence).page 1).X oddIndex :=
  (oddPage ⊗ₘ (oddPage ≫ d₁)) ≫ oddUnitProduct

private theorem leftNativeTerm_formula : leftNativeTerm =
    (doubleA ⊗ₘ 𝟙 A) ≫ multiplication01 ≫ oddPage := by
  dsimp only [leftNativeTerm]
  rw [oddPage_boundary]
  have ht : (doubleA ⊗ₘ 𝟙 A) ≫ (unitPage ⊗ₘ oddPage) =
      (doubleA ≫ unitPage) ⊗ₘ oddPage := by
    rw [tensorHom_comp_tensorHom, Category.id_comp]
  rw [← ht, Category.assoc, unitPage_oddPage]

private theorem rightNativeTerm_formula : rightNativeTerm =
    (𝟙 A ⊗ₘ doubleA) ≫ multiplication10 ≫ oddPage := by
  dsimp only [rightNativeTerm]
  rw [oddPage_boundary]
  have ht : (𝟙 A ⊗ₘ doubleA) ≫ (oddPage ⊗ₘ unitPage) =
      oddPage ⊗ₘ (doubleA ≫ unitPage) := by
    rw [tensorHom_comp_tensorHom, Category.id_comp]
  rw [← ht, Category.assoc, oddPage_unitPage]

private theorem leftNativeTerm_interval : leftNativeTerm = leftBoundaryProduct ≫
    intervalToPageAt X 1 (by omega) oddIndex (-1) 1 rfl rfl := by
  rw [leftNativeTerm_formula, leftBoundaryProduct_formula]
  simp only [oddPage, Category.assoc]

private theorem rightNativeTerm_interval : rightNativeTerm = rightBoundaryProduct ≫
    intervalToPageAt X 1 (by omega) oddIndex (-1) 1 rfl rfl := by
  rw [rightNativeTerm_formula, rightBoundaryProduct_formula]
  simp only [oddPage, Category.assoc]

private theorem leftNativeTerm_value :
    leftNativeTerm.hom ((1 : R) ⊗ₜ[ℤ] 1) = oddPage.hom (2 : R) := by
  rw [leftNativeTerm_interval]
  change (intervalToPageAt X 1 (by omega) oddIndex (-1) 1 rfl rfl).hom
    (leftBoundaryProduct.hom ((1 : R) ⊗ₜ[ℤ] 1)) = _
  rw [leftBoundaryProduct_value]
  rfl

private theorem rightNativeTerm_value :
    rightNativeTerm.hom ((1 : R) ⊗ₜ[ℤ] 1) = oddPage.hom (2 : R) := by
  rw [rightNativeTerm_interval]
  change (intervalToPageAt X 1 (by omega) oddIndex (-1) 1 rfl rfl).hom
    (rightBoundaryProduct.hom ((1 : R) ⊗ₜ[ℤ] 1)) = _
  rw [rightBoundaryProduct_value]
  rfl

private theorem native_terms_equal : leftNativeTerm = rightNativeTerm := by
  rw [leftNativeTerm_interval, rightNativeTerm_interval, boundary_products_equal]

private abbrev squareDifferential : A ⊗ A ⟶
    ((X.skeletalSpectralSequence).page 1).X oddIndex :=
  (oddPage ⊗ₘ oddPage) ≫ product.pagePair 1 (by omega) oddIndex oddIndex ≫
    ((X.skeletalSpectralSequence).page 1).d squareIndex oddIndex

private theorem native_signed_Leibniz :
    squareDifferential = leftNativeTerm - rightNativeTerm := by
  have h := product.pagePair_leibniz 1 (by omega) oddIndex oddIndex
  have hs := congrArg (fun f => (oddPage ⊗ₘ oddPage) ≫ f) h
  have hsign : ((-1 : ℤ).negOnePow : ℤ) = -1 := by decide
  simpa only [squareDifferential, leftNativeTerm, rightNativeTerm, oddUnitProduct,
    unitOddProduct, IntervalPairing.pagePairTo, oddIndex, unitIndex, squareIndex,
    Preadditive.comp_add, Preadditive.comp_zsmul, tensorHom_comp_tensorHom,
    Category.comp_id, Category.id_comp, Category.assoc, hsign, neg_one_smul,
    sub_eq_add_neg] using hs

private def twice : F ⟶ F where
  app i := 𝟙 (F.obj i) + 𝟙 (F.obj i)
  naturality i j f := by
    simp only [Preadditive.comp_add, Preadditive.add_comp,
      Category.id_comp, Category.comp_id]

private theorem twice_nonidentity : twice ≠ 𝟙 F := by
  intro h
  have hc := congrArg (fun η : F ⟶ F => totalIso.inv ≫ η.app ⊤ ≫ totalIso.hom) h
  have he : (𝟙 K + 𝟙 K : K ⟶ K) = 𝟙 K := by
    simpa only [twice, NatTrans.id_app, Preadditive.comp_add, Preadditive.add_comp,
      Category.id_comp, Category.comp_id, Iso.inv_hom_id] using hc
  have hv := congrArg (fun f : K ⟶ K => (f.f 0).hom (1 : R)) he
  change (2 : R) = 1 at hv
  norm_num at hv

private theorem twice_compatible : filtered.Compatible filtered twice (𝟙 F) twice := by
  intro n m
  change ((𝟙 _ + 𝟙 _) ⊗ₘ 𝟙 _) ≫ filtered.total.pair n m =
    filtered.total.pair n m ≫ (𝟙 _ + 𝟙 _)
  simp only [MonoidalPreadditive.add_tensor, tensorHom_id, id_whiskerRight,
    Preadditive.add_comp, Preadditive.comp_add, Category.id_comp, Category.comp_id]

private abbrev twiceSpectral : X ⟶ X := ofMonicComplexDiagramMap
  (fun f => filtration_mono f) (fun f => filtration_mono f) twice
private abbrev idSpectral : X ⟶ X := ofMonicComplexDiagramMap
  (fun f => filtration_mono f) (fun f => filtration_mono f) (𝟙 F)

-- The native interval edge is the actual first-page chart inverse.
example : intervalToPageAt X 1 (by omega) oddIndex (-1) 1 rfl rfl = oddChart.inv :=
  intervalToPageAt_first X oddIndex (-1) 1 rfl rfl

-- Its differential is multiplication by two on the actual unit class.
example : oddPage ≫ d₁ = doubleA ≫ unitPage := oddPage_boundary

-- Native odd-unit multiplication is nonzero on a concrete pure tensor.
example : ((oddPage ⊗ₘ unitPage) ≫ oddUnitProduct).hom ((2 : R) ⊗ₜ[ℤ] 1) ≠ 0 := by
  rw [oddPage_unitPage]
  exact oddPage_two_nonzero

-- The opposite input order gives the same nonzero class on this tensor.
example : ((unitPage ⊗ₘ oddPage) ≫ unitOddProduct).hom ((1 : R) ⊗ₜ[ℤ] 2) ≠ 0 := by
  rw [unitPage_oddPage]
  exact oddPage_two_nonzero

-- Both native differential terms are separately nonzero.
example : leftNativeTerm.hom ((1 : R) ⊗ₜ[ℤ] 1) ≠ 0 := by
  rw [leftNativeTerm_value]
  exact oddPage_two_nonzero

example : rightNativeTerm.hom ((1 : R) ⊗ₜ[ℤ] 1) ≠ 0 := by
  rw [rightNativeTerm_value]
  exact oddPage_two_nonzero

-- The odd total cochain degree cancels the two terms.
example : leftNativeTerm - rightNativeTerm = 0 := by
  rw [native_terms_equal, sub_self]

-- The same native page detects the incorrect unsigned sum.
example : (leftNativeTerm + rightNativeTerm).hom ((1 : R) ⊗ₜ[ℤ] 1) =
    oddPage.hom (4 : R) := by
  simp only [ModuleCat.hom_add, LinearMap.add_apply,
    leftNativeTerm_value, rightNativeTerm_value, ← map_add]
  congr 1
  decide

example : (leftNativeTerm + rightNativeTerm).hom ((1 : R) ⊗ₜ[ℤ] 1) ≠ 0 := by
  have hv : (leftNativeTerm + rightNativeTerm).hom ((1 : R) ⊗ₜ[ℤ] 1) =
      oddPage.hom (4 : R) := by
    simp only [ModuleCat.hom_add, LinearMap.add_apply,
      leftNativeTerm_value, rightNativeTerm_value, ← map_add]
    congr 1
    decide
  rw [hv]
  exact oddPage_four_nonzero

-- The displayed equality is the native page Leibniz law, not an imposed page condition.
example : squareDifferential = leftNativeTerm - rightNativeTerm := native_signed_Leibniz

example : squareDifferential = 0 := by
  rw [native_signed_Leibniz, native_terms_equal, sub_self]

-- The coefficient map used for page naturality is genuinely nonidentity.
example : twice ≠ 𝟙 F := twice_nonidentity

example :
    (((twiceSpectral.spectralSequencePageMap skeletalPageCore 1 (by omega)).f oddIndex) ⊗ₘ
      ((idSpectral.spectralSequencePageMap skeletalPageCore 1 (by omega)).f unitIndex)) ≫
        product.pagePair 1 (by omega) oddIndex unitIndex =
      product.pagePair 1 (by omega) oddIndex unitIndex ≫
        (twiceSpectral.spectralSequencePageMap skeletalPageCore 1 (by omega)).f oddIndex :=
  twice_compatible.pagePair
    (fun f => filtration_mono f) (fun f => filtration_mono f) (fun f => filtration_mono f)
    (fun f => filtration_mono f) (fun f => filtration_mono f) (fun f => filtration_mono f)
    1 (by omega) oddIndex unitIndex

-- The same map commutes with the literal relative-cohomology representative edge.
example : intervalToPageAt X 1 (by omega) oddIndex (-1) 1 rfl rfl ≫
      (twiceSpectral.spectralSequencePageMap skeletalPageCore 1 (by omega)).f oddIndex =
    Hom.intervalComponent twiceSpectral (-1) 0 1 (by omega) ≫
      intervalToPageAt X 1 (by omega) oddIndex (-1) 1 rfl rfl :=
  intervalToPageAt_naturality twiceSpectral 1 (by omega) oddIndex (-1) 1 rfl rfl

end MathlibExtTest.FilteredDGPairing.IntegralNativePages
