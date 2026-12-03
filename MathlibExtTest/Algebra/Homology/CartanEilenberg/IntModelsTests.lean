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
  fun Y => ModuleCat.projective_of_free (Module.Basis.ofVectorSpace ℚ Y)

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
      have h0 : (boundaryAugmentation p).f 0 = boundariesMap augmentation p :=
        ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _
      have hMap : IsIso (boundariesMap augmentation p) := by
        change IsIso ((boundariesFunctor C (ComplexShape.down ℤ) p).map augmentation)
        infer_instance
      exact h0.symm ▸ hMap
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
      have h0 : (homologyAugmentation p).f 0 = homologyMap augmentation p :=
        ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _
      have hMap : IsIso (homologyMap augmentation p) := by
        change IsIso ((homologyFunctor C (ComplexShape.down ℤ) p).map augmentation)
        infer_instance
      exact h0.symm ▸ hMap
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
    have : ∀ n : ℕ, IsIso ((boundaryAugmentation p).f n) :=
      boundaryAugmentation_component_isIso p
    have : IsIso (boundaryAugmentation p) := HomologicalComplex.Hom.isIso_of_components _
    exact quasiIso_of_isIso _

private def homologyResolution (p : ℤ) : ProjectiveResolution (original.homology p) where
  complex := hHomologyCx bicomplex p
  projective _ := inferInstance
  π := homologyAugmentation p
  quasiIso := by
    have : ∀ n : ℕ, IsIso ((homologyAugmentation p).f n) :=
      homologyAugmentation_component_isIso p
    have : IsIso (homologyAugmentation p) := HomologicalComplex.Hom.isIso_of_components _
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

private theorem zsmul_identity_comm {X Y : C} (f : X ⟶ Y) (n : ℤ) :
    (n • 𝟙 X) ≫ f = f ≫ (n • 𝟙 Y) :=
  (Preadditive.zsmul_comp (𝟙 X) f n).trans
    ((congrArg (fun g => n • g) (Category.id_comp f)).trans
      ((congrArg (fun g => n • g) (Category.comp_id f)).symm.trans
        (Preadditive.comp_zsmul f (𝟙 Y) n).symm))

private theorem triple_augmentation_square :
    colZeroMap tripleBicomplex ≫ model.aug = model.aug ≫ tripleOriginal := by
  apply HomologicalComplex.hom_ext
  intro p
  have hs : (colZeroMap tripleBicomplex).f p =
      (3 : ℤ) • 𝟙 ((model.bicomplex.flip.X 0).X p) := by
    change (((3 : ℤ) • 𝟙 model.bicomplex).f p).f 0 = _
    exact (congrArg (fun g : model.bicomplex.X p ⟶ model.bicomplex.X p => g.f 0)
      (HomologicalComplex.zsmul_f_apply (3 : ℤ) (𝟙 model.bicomplex) p)).trans
        (HomologicalComplex.zsmul_f_apply (3 : ℤ) (𝟙 (model.bicomplex.X p)) 0)
  have ht : tripleOriginal.f p = (3 : ℤ) • 𝟙 (original.X p) :=
    HomologicalComplex.zsmul_f_apply (3 : ℤ) (𝟙 original) p
  change (colZeroMap tripleBicomplex).f p ≫ model.aug.f p =
    model.aug.f p ≫ tripleOriginal.f p
  exact (congrArg (fun g => g ≫ model.aug.f p) hs).trans
    ((zsmul_identity_comm (model.aug.f p) (3 : ℤ)).trans
      (congrArg (fun g => model.aug.f p ≫ g) ht).symm)

private def originalHomologyIso (p : ℤ) : original.homology p ≅ V :=
  (ShortComplex.HomologyData.ofZeros (original.sc p) rfl rfl).left.homologyIso

private theorem selected_π_isIso (p : ℤ) : IsIso ((model.homologyResolution p).π) := by
  have : ∀ n : ℕ, IsIso ((homologyAugmentation p).f n) :=
    homologyAugmentation_component_isIso p
  have hAug : IsIso (homologyAugmentation p) := HomologicalComplex.Hom.isIso_of_components _
  have : IsIso (model.homologyAug p) := hAug
  rw [← model.homologyResolution_from_aug p]
  infer_instance

private def selectedRowZeroIso (p : ℤ) : (model.homologyResolution p).complex.X 0 ≅ V := by
  have := selected_π_isIso p
  haveI : IsIso ((model.homologyResolution p).π.f 0) := by
    change IsIso ((HomologicalComplex.eval C (ComplexShape.down ℕ) 0).map
      (model.homologyResolution p).π)
    infer_instance
  exact asIso ((model.homologyResolution p).π.f 0) ≪≫ originalHomologyIso p

private theorem triple_row_decode (p : ℤ) :
    (selectedRowZeroIso p).inv ≫
      (model.homologyResolutionMap model tripleBicomplex p).f 0 ≫
        (selectedRowZeroIso p).hom = (3 : ℤ) • 𝟙 V := by
  have := selected_π_isIso p
  have : IsIso ((model.homologyResolution p).π.f 0) := by
    change IsIso ((HomologicalComplex.eval C (ComplexShape.down ℕ) 0).map
      (model.homologyResolution p).π)
    infer_instance
  let ρ := (model.homologyResolution p).π.f 0
  let w := (model.homologyResolutionMap model tripleBicomplex p).f 0
  have hRaw : w ≫ ρ =
      ρ ≫ ((ChainComplex.single₀ C).map (homologyMap tripleOriginal p)).f 0 :=
    HomologicalComplex.congr_hom
      (model.homologyResolutionMap_comp_π model tripleOriginal tripleBicomplex
        triple_augmentation_square p) 0
  have h0 : w ≫ ρ = ρ ≫ homologyMap tripleOriginal p :=
    hRaw.trans (congrArg (fun g => ρ ≫ g)
      (ChainComplex.single₀_map_f_zero (homologyMap tripleOriginal p)))
  have hTriple : homologyMap tripleOriginal p = (3 : ℤ) • 𝟙 (original.homology p) := by
    let H := homologyFunctor C (ComplexShape.down ℤ) p
    exact (H.map_zsmul (f := 𝟙 original) (r := (3 : ℤ))).trans
      (congrArg (fun g => (3 : ℤ) • g) (H.map_id original))
  have h3 : w ≫ ρ = ρ ≫ ((3 : ℤ) • 𝟙 (original.homology p)) :=
    h0.trans (congrArg (fun g : original.homology p ⟶ original.homology p => ρ ≫ g) hTriple)
  have hw : w = (3 : ℤ) • 𝟙 ((model.homologyResolution p).complex.X 0) :=
    (cancel_mono ρ).1 (h3.trans (zsmul_identity_comm ρ (3 : ℤ)).symm)
  let e := selectedRowZeroIso p
  have hConj : e.inv ≫ ((3 : ℤ) • 𝟙 ((model.homologyResolution p).complex.X 0)) ≫
      e.hom = (3 : ℤ) • 𝟙 V :=
    (congrArg (fun g => e.inv ≫ g) (zsmul_identity_comm e.hom (3 : ℤ))).trans
      ((Category.assoc e.inv e.hom ((3 : ℤ) • 𝟙 V)).symm.trans
        ((congrArg (fun g => g ≫ ((3 : ℤ) • 𝟙 V)) e.inv_hom_id).trans
          (Category.id_comp ((3 : ℤ) • 𝟙 V))))
  exact (congrArg (fun g => e.inv ≫ g ≫ e.hom) hw).trans hConj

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
