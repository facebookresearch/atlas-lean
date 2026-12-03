/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import MathlibExt.Algebra.Homology.HomologicalComplex.CyclesComplex
public import MathlibExt.Algebra.Homology.CartanEilenberg.IntAugmentationMaps
public import MathlibExt.Algebra.Homology.CartanEilenberg.IntRowSplitting
public meta import Mathlib.Tactic

/-!
# A full-integer CE model and a nonidentity resolution map

The original complex has the rational module in every integer degree and zero
differentials. Its CE model has that row in resolution degree zero and zero
rows elsewhere. The boundary/homology resolution data below are constructed
from the actual augmentations, with their quasi-isomorphisms earned from
degreewise isomorphisms.

The caller multiplies the actual original complex and bicomplex by three. It
decodes the selected Nat row-resolution map through its actual augmentation,
including in original degree -7, and checks the value 3 on the unit. The map
therefore differs from both zero and the identity.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂

namespace MathlibExtTest.CartanEilenbergIntModels

private abbrev C := ModuleCat ℚ
private abbrev V : C := ModuleCat.of ℚ ℚ

private instance instAllRationalModulesProjective : ∀ Y : C, Projective Y :=
  fun Y => ModuleCat.projective_of_free (Basis.ofVectorSpace ℚ Y)

private def original : ChainComplex C ℤ :=
  (zeroDifferentialFunctor (C := C) (ComplexShape.down ℤ)).obj (fun _ => V)

private def bicomplex : HomologicalComplex₂ C (ComplexShape.down ℤ) (ComplexShape.down ℤ) :=
  (zeroDifferentialFunctor (C := ChainComplex C ℤ) (ComplexShape.down ℤ)).obj
    (fun _ => (HomologicalComplex.single C (ComplexShape.down ℤ) 0).obj V)

private def augmentationIso : bicomplex.flip.X 0 ≅ original :=
  HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl V) (by
    intro i j _
    change (𝟙 V) ≫ (0 : V ⟶ V) = (0 : V ⟶ V) ≫ (𝟙 V)
    exact (Category.id_comp (0 : V ⟶ V)).trans (Category.comp_id (0 : V ⟶ V)).symm)

private abbrev augmentation : bicomplex.flip.X 0 ⟶ original := augmentationIso.hom

private theorem cell_isZero (p q : ℤ) (hq : q ≠ 0) : IsZero ((bicomplex.X p).X q) :=
  HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℤ) 0 V q hq

private theorem row_isZero (q : ℤ) (hq : q ≠ 0) : IsZero (bicomplex.flip.X q) := by
  rw [IsZero.iff_id_eq_zero]
  apply HomologicalComplex.hom_ext
  intro p
  exact (cell_isZero p q hq).eq_of_src _ _

private theorem vertical_zero : bicomplex.flip.d 1 0 = 0 := by
  ext p
  rfl

private def boundaryAugmentation (p : ℤ) :
    hBoundaries bicomplex p ⟶ (ChainComplex.single₀ C).obj (original.boundaries p) :=
  (ChainComplex.toSingle₀Equiv (hBoundaries bicomplex p) (original.boundaries p)).symm
    ⟨boundariesMap augmentation p, by
      change boundariesMap (bicomplex.flip.d 1 0) p ≫ boundariesMap augmentation p = 0
      rw [vertical_zero, boundariesMap_zero, zero_comp]⟩

private def homologyAugmentation (p : ℤ) :
    hHomologyCx bicomplex p ⟶ (ChainComplex.single₀ C).obj (original.homology p) :=
  (ChainComplex.toSingle₀Equiv (hHomologyCx bicomplex p) (original.homology p)).symm
    ⟨homologyMap augmentation p, by
      change homologyMap (bicomplex.flip.d 1 0) p ≫ homologyMap augmentation p = 0
      rw [vertical_zero, homologyMap_zero, zero_comp]⟩

private theorem boundaryAugmentation_component_isIso (p : ℤ) (n : ℕ) :
    IsIso ((boundaryAugmentation p).f n) := by
  cases n with
  | zero =>
      rw [ChainComplex.toSingle₀Equiv_symm_apply_f_zero]
      change IsIso ((boundariesFunctor C (ComplexShape.down ℤ) p).map augmentation)
      infer_instance
  | succ n =>
      have hSource : IsZero ((hBoundaries bicomplex p).X (n + 1)) :=
        (boundariesFunctor C (ComplexShape.down ℤ) p).map_isZero
          (row_isZero ((n + 1 : ℕ) : ℤ) (by omega))
      have hTarget := HomologicalComplex.isZero_single_obj_X
        (ComplexShape.down ℕ) 0 (original.boundaries p) (n + 1) (by omega)
      exact hSource.isIso hTarget _

private theorem homologyAugmentation_component_isIso (p : ℤ) (n : ℕ) :
    IsIso ((homologyAugmentation p).f n) := by
  cases n with
  | zero =>
      rw [ChainComplex.toSingle₀Equiv_symm_apply_f_zero]
      change IsIso ((homologyFunctor C (ComplexShape.down ℤ) p).map augmentation)
      infer_instance
  | succ n =>
      have hSource : IsZero ((hHomologyCx bicomplex p).X (n + 1)) :=
        (homologyFunctor C (ComplexShape.down ℤ) p).map_isZero
          (row_isZero ((n + 1 : ℕ) : ℤ) (by omega))
      have hTarget := HomologicalComplex.isZero_single_obj_X
        (ComplexShape.down ℕ) 0 (original.homology p) (n + 1) (by omega)
      exact hSource.isIso hTarget _

private def boundaryResolution (p : ℤ) : ProjectiveResolution (original.boundaries p) where
  complex := hBoundaries bicomplex p
  projective _ := inferInstance
  π := boundaryAugmentation p
  quasiIso := by
    letI : ∀ n : ℕ, IsIso ((boundaryAugmentation p).f n) :=
      boundaryAugmentation_component_isIso p
    letI : IsIso (boundaryAugmentation p) := HomologicalComplex.Hom.isIso_of_components _
    exact quasiIso_of_isIso _

private def homologyResolution (p : ℤ) : ProjectiveResolution (original.homology p) where
  complex := hHomologyCx bicomplex p
  projective _ := inferInstance
  π := homologyAugmentation p
  quasiIso := by
    letI : ∀ n : ℕ, IsIso ((homologyAugmentation p).f n) :=
      homologyAugmentation_component_isIso p
    letI : IsIso (homologyAugmentation p) := HomologicalComplex.Hom.isIso_of_components _
    exact quasiIso_of_isIso _

private def model : CartanEilenbergResolutionInt original where
  bicomplex := bicomplex
  vanishes p q hq := cell_isZero p q (by omega)
  col_zero p hp q := by
    by_cases hq : q = 0
    · subst q
      simpa [bicomplex, original, zeroDifferentialFunctor, HomologicalComplex.single] using hp
    · exact cell_isZero p q hq
  projective _ _ := inferInstance
  aug := augmentation
  aug_vertical_zero p := by
    change (bicomplex.flip.d 1 0).f p ≫ augmentation.f p = 0
    rw [vertical_zero]
    simp
  boundariesAug := boundaryAugmentation
  homologyAug := homologyAugmentation
  boundaries_aug_zero p := ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _
  homology_aug_zero p := ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _
  boundaries_resolution p := ⟨boundaryResolution p, rfl, rfl⟩
  homology_resolution p := ⟨homologyResolution p, rfl, rfl⟩

private def tripleOriginal : original ⟶ original := (3 : ℤ) • 𝟙 original
private def tripleBicomplex : model.bicomplex ⟶ model.bicomplex :=
  (3 : ℤ) • 𝟙 model.bicomplex

private theorem triple_augmentation_square :
    colZeroMap tripleBicomplex ≫ model.aug = model.aug ≫ tripleOriginal := by
  ext p
  simp [tripleBicomplex, tripleOriginal, colZeroMap,
    Preadditive.zsmul_comp, Preadditive.comp_zsmul]

private def originalHomologyIso (p : ℤ) : original.homology p ≅ V :=
  (ShortComplex.HomologyData.ofZeros (original.sc p) rfl rfl).left.homologyIso

private theorem selected_π_isIso (p : ℤ) : IsIso ((model.homologyResolution p).π) := by
  haveI : ∀ n : ℕ, IsIso ((homologyAugmentation p).f n) :=
    homologyAugmentation_component_isIso p
  haveI : IsIso (model.homologyAug p) := HomologicalComplex.Hom.isIso_of_components _
  rw [← model.homologyResolution_from_aug p]
  infer_instance

private def selectedRowZeroIso (p : ℤ) : (model.homologyResolution p).complex.X 0 ≅ V := by
  haveI := selected_π_isIso p
  haveI : IsIso ((model.homologyResolution p).π.f 0) := by
    change IsIso ((HomologicalComplex.eval C (ComplexShape.down ℕ) 0).map
      (model.homologyResolution p).π)
    infer_instance
  exact asIso ((model.homologyResolution p).π.f 0) ≪≫ originalHomologyIso p

private theorem triple_row_decode (p : ℤ) :
    (selectedRowZeroIso p).inv ≫
      (model.homologyResolutionMap model tripleBicomplex p).f 0 ≫
        (selectedRowZeroIso p).hom = (3 : ℤ) • 𝟙 V := by
  haveI := selected_π_isIso p
  haveI : IsIso ((model.homologyResolution p).π.f 0) := by
    change IsIso ((HomologicalComplex.eval C (ComplexShape.down ℕ) 0).map
      (model.homologyResolution p).π)
    infer_instance
  have h := (model.homologyResolutionHom model tripleOriginal tripleBicomplex
    triple_augmentation_square p).hom_f_zero_comp_π_f_zero
  rw [ChainComplex.single₀_map_f_zero] at h
  have hTriple : homologyMap tripleOriginal p = (3 : ℤ) • 𝟙 (original.homology p) := by
    change (homologyFunctor C (ComplexShape.down ℤ) p).map ((3 : ℤ) • 𝟙 original) = _
    simp
  rw [hTriple] at h
  dsimp only [selectedRowZeroIso, Iso.trans_hom, Iso.trans_inv, asIso_hom, asIso_inv]
  simp only [Category.assoc]
  rw [h, Preadditive.comp_zsmul, Category.comp_id]
  simp [Category.assoc, Preadditive.zsmul_comp, Preadditive.comp_zsmul]

example :
    (((selectedRowZeroIso (-7)).inv ≫
      (model.homologyResolutionMap model tripleBicomplex (-7)).f 0 ≫
        (selectedRowZeroIso (-7)).hom).hom) 1 = 3 := by
  rw [triple_row_decode]
  norm_num

example :
    (selectedRowZeroIso (-7)).inv ≫
      (model.homologyResolutionMap model tripleBicomplex (-7)).f 0 ≫
        (selectedRowZeroIso (-7)).hom ≠ 𝟙 V := by
  rw [triple_row_decode]
  intro h
  have h1 := congrArg (fun f : V ⟶ V => f.hom 1) h
  norm_num at h1

example :
    (selectedRowZeroIso 11).inv ≫
      (model.homologyResolutionMap model tripleBicomplex 11).f 0 ≫
        (selectedRowZeroIso 11).hom ≠ 0 := by
  rw [triple_row_decode]
  intro h
  have h1 := congrArg (fun f : V ⟶ V => f.hom 1) h
  norm_num at h1

#print axioms triple_row_decode

end MathlibExtTest.CartanEilenbergIntModels

#print axioms HomologicalComplex.boundariesFunctor
#print axioms HomologicalComplex.boundariesFunctor_additive
#print axioms HomologicalComplex.incomingImageKernelIso_naturality
#print axioms CategoryTheory.CartanEilenbergResolutionInt
#print axioms CategoryTheory.CartanEilenbergResolutionInt.boundaryResolution
#print axioms CategoryTheory.CartanEilenbergResolutionInt.boundaryResolution_complex
#print axioms CategoryTheory.CartanEilenbergResolutionInt.boundaryResolution_π
#print axioms CategoryTheory.CartanEilenbergResolutionInt.homologyResolution
#print axioms CategoryTheory.CartanEilenbergResolutionInt.homologyResolution_complex
#print axioms CategoryTheory.CartanEilenbergResolutionInt.homologyResolution_π
#print axioms CategoryTheory.CartanEilenbergResolutionInt.verticalMap_aug
#print axioms CategoryTheory.CartanEilenbergResolutionInt.columnAugmentation
#print axioms CategoryTheory.CartanEilenbergResolutionInt.cyclesAugmentation
#print axioms CategoryTheory.CartanEilenbergResolutionInt.rowSplittingNat
#print axioms CategoryTheory.CartanEilenbergResolutionInt.rowSplitting
#print axioms CategoryTheory.CartanEilenbergResolutionInt.signedRowHomologyComplexIsoInt
#print axioms CategoryTheory.CartanEilenbergResolutionInt.signedRowLeftDerivedIso
#print axioms CategoryTheory.CartanEilenbergResolutionInt.homologyComplexMap_comp_aug
#print axioms CategoryTheory.CartanEilenbergResolutionInt.homologyResolutionMap
#print axioms CategoryTheory.CartanEilenbergResolutionInt.homologyResolutionMap_comp_π
#print axioms CategoryTheory.CartanEilenbergResolutionInt.homologyResolutionHom
#print axioms CategoryTheory.CartanEilenbergResolutionInt.homologyInjectiveResolution
#print axioms CategoryTheory.CartanEilenbergResolutionInt.homologyInjectiveResolutionHom
#print axioms CategoryTheory.CartanEilenbergResolutionInt.totalAugmentation
#print axioms CategoryTheory.CartanEilenbergResolutionInt.mappedTotalAugmentation
#print axioms CategoryTheory.CartanEilenbergResolutionInt.columnComplexMap_comp_augmentation
#print axioms CategoryTheory.CartanEilenbergResolutionInt.cyclesComplexMap_comp_augmentation
#print axioms CategoryTheory.CartanEilenbergResolutionInt.totalAugmentation_naturality
#print axioms CategoryTheory.CartanEilenbergResolutionInt.mappedTotalAugmentation_naturality
#print axioms CategoryTheory.Functor.leftHyperDerivedOfInt
#print axioms CategoryTheory.Functor.leftHyperDerivedBicomplexMapInt_comp
#print axioms CategoryTheory.Functor.rightHyperDerivedOfInt
#print axioms CategoryTheory.Functor.rightMappedTotalHomologyIsoInt
#print axioms CategoryTheory.Functor.rightHyperDerivedBicomplexMapInt_comp
#print axioms CochainComplex.InjectiveCartanEilenbergResolutionInt.cochainBicomplex
#print axioms CochainComplex.InjectiveCartanEilenbergResolutionInt.injective
#print axioms CochainComplex.InjectiveCartanEilenbergResolutionInt.productTotalAugmentation
open CochainComplex.InjectiveCartanEilenbergResolutionInt in
#print axioms productTotalAugmentation_πTotal_zero
open CochainComplex.InjectiveCartanEilenbergResolutionInt in
#print axioms productTotalAugmentation_πTotal_ne_zero
#print axioms CochainComplex.InjectiveCartanEilenbergResolutionInt.mappedProductTotalAugmentation
open CochainComplex.InjectiveCartanEilenbergResolutionInt in
#print axioms mappedProductTotalAugmentation_πMappedTotal_zero
#print axioms HomologicalComplex.Splitting.ofProjectiveImagesAndHomology
#print axioms HomologicalComplex.isSplit_of_projectiveImagesAndHomology
#print axioms HomologicalComplex.Splitting.preservesLeftHomologyOf
#print axioms HomologicalComplex.Splitting.preservesRightHomologyOf
#print axioms HomologicalComplex.Splitting.mappedHomologyData
#print axioms HomologicalComplex.Splitting.hasHomology_map
#print axioms HomologicalComplex.Splitting.mapHomologyIso
#print axioms HomologicalComplex.Splitting.mapHomologyIso_naturality
#print axioms HomologicalComplex.Splitting.mapHomologyIso_eq
#print axioms HomologicalComplex.Splitting.homologyInclusion_comp_map_comp_projection
#print axioms HomologicalComplex₂.verticalHomologyComplexMapFunctorIso
#print axioms HomologicalComplex₂.verticalHomologyComplexMapFunctorIso_hom_f
#print axioms HomologicalComplex₂.verticalHomologyComplexMapFunctorIso_inv_f
#print axioms HomologicalComplex₂.verticalHomologyComplexMapFunctorIso_naturality
#print axioms HomologicalComplex₂.signedVerticalHomologyComplex
#print axioms HomologicalComplex₂.signedVerticalHomologyComplexMap
#print axioms HomologicalComplex₂.signedVerticalHomologyComplexMap_id
#print axioms HomologicalComplex₂.signedVerticalHomologyComplexMap_comp
#print axioms HomologicalComplex₂.signedVerticalHomologyComplexIso
#print axioms HomologicalComplex₂.signedVerticalHomologyComplexIso_hom_f
#print axioms HomologicalComplex₂.signedVerticalHomologyComplexIso_inv_f
#print axioms HomologicalComplex₂.signedVerticalHomologyComplexIso_naturality
#print axioms HomologicalComplex₂.signedVerticalHomologyLeftDerivedIso
