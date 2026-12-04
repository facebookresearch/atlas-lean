/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.CartanEilenberg.IntTotalAugmentationQuasiIso
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public meta import Mathlib.Tactic

/-!
# Actual bounded CE data and signed integer total coordinates

The original complex is an actual shifted zero extension of a nonzero
nonnegative complex with an identity differential. Its CE boundary/homology
resolutions and termwise bound are constructed before the total-QI theorem.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂
open CategoryTheory.CartanEilenbergResolutionInt

namespace MathlibExtTest.CartanEilenbergIntTotalAugmentation

private abbrev C := ModuleCat ℚ
private abbrev V : C := ModuleCat.of ℚ ℚ

private instance intGridHasTotal
    (K : HomologicalComplex₂ C (ComplexShape.down ℤ) (ComplexShape.down ℤ)) :
    K.HasTotal (ComplexShape.down ℤ) := fun n => by
  infer_instance

/-- A genuine nonnegative complex: its first differential is the identity,
and all original terms are nonzero rational modules. -/
private def originalNat : ChainComplex C ℕ :=
  ChainComplex.of (fun _ => V)
    (fun n => if n = 0 then 𝟙 V else 0)
    (fun n => by
      change (if n + 1 = 0 then 𝟙 V else 0) ≫
        (if n = 0 then 𝟙 V else 0) = 0
      rw [if_neg (by omega), zero_comp])

private def original (b : ℤ) : ChainComplex C ℤ :=
  originalNat.extend (ComplexShape.embeddingDownNatToIntShift b)

private theorem original_zero_below (b p : ℤ) (hp : p < b) :
    IsZero ((original b).X p) :=
  HomologicalComplex.isZero_extendDownNatToIntShift_X_lt originalNat b p hp

private def originalAtBoundIso (b : ℤ) : (original b).X b ≅ V :=
  originalNat.extendXIso (ComplexShape.embeddingDownNatToIntShift b) (by
    change b + 0 = b
    exact add_zero b)

private def bicomplex (b : ℤ) :
    HomologicalComplex₂ C (ComplexShape.down ℤ) (ComplexShape.down ℤ) :=
  resolutionZeroTarget (original b)

private def augmentationIso (b : ℤ) : (bicomplex b).flip.X 0 ≅ original b :=
  resolutionZeroRowIso (original b)

private abbrev augmentation (b : ℤ) : (bicomplex b).flip.X 0 ⟶ original b :=
  (augmentationIso b).hom

private theorem cell_isZero (b p q : ℤ) (hq : q ≠ 0) :
    IsZero (((bicomplex b).X p).X q) :=
  resolutionZeroTarget_cell_isZero (original b) p q hq

private theorem row_isZero (b q : ℤ) (hq : q ≠ 0) :
    IsZero ((bicomplex b).flip.X q) := by
  change IsZero (((HomologicalComplex.single (ChainComplex C ℤ)
    (ComplexShape.down ℤ) 0).obj (original b)).X q)
  exact HomologicalComplex.isZero_single_obj_X
    (ComplexShape.down ℤ) 0 (original b) q hq

private theorem vertical_zero (b : ℤ) : (bicomplex b).flip.d 1 0 = 0 := by
  change ((HomologicalComplex.single (ChainComplex C ℤ)
    (ComplexShape.down ℤ) 0).obj (original b)).d 1 0 = 0
  rw [HomologicalComplex.single_obj_d]

private def boundaryAugmentation (b p : ℤ) :
    hBoundaries (bicomplex b) p ⟶ (ChainComplex.single₀ C).obj ((original b).boundaries p) :=
  (ChainComplex.toSingle₀Equiv (hBoundaries (bicomplex b) p)
    ((original b).boundaries p)).symm
    ⟨boundariesMap (augmentation b) p, by
      change boundariesMap ((bicomplex b).flip.d 1 0) p ≫
        boundariesMap (augmentation b) p = 0
      rw [vertical_zero, boundariesMap_zero, zero_comp]⟩

private def homologyAugmentation (b p : ℤ) :
    hHomologyCx (bicomplex b) p ⟶ (ChainComplex.single₀ C).obj ((original b).homology p) :=
  (ChainComplex.toSingle₀Equiv (hHomologyCx (bicomplex b) p)
    ((original b).homology p)).symm
    ⟨homologyMap (augmentation b) p, by
      change homologyMap ((bicomplex b).flip.d 1 0) p ≫
        homologyMap (augmentation b) p = 0
      rw [vertical_zero, homologyMap_zero, zero_comp]⟩

private theorem boundaryAugmentation_component_isIso (b p : ℤ) (n : ℕ) :
    IsIso ((boundaryAugmentation b p).f n) := by
  cases n with
  | zero =>
      have h : (boundaryAugmentation b p).f 0 = boundariesMap (augmentation b) p :=
        ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _
      have hMap : IsIso (boundariesMap (augmentation b) p) := by
        change IsIso ((boundariesFunctor C (ComplexShape.down ℤ) p).map (augmentation b))
        infer_instance
      exact h.symm ▸ hMap
  | succ n =>
      have hSource : IsZero ((hBoundaries (bicomplex b) p).X (n + 1)) :=
        (boundariesFunctor C (ComplexShape.down ℤ) p).map_isZero
          (row_isZero b ((n + 1 : ℕ) : ℤ) (by omega))
      exact hSource.isIso
        (HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) 0
          ((original b).boundaries p) (n + 1) (by omega)) _

private theorem homologyAugmentation_component_isIso (b p : ℤ) (n : ℕ) :
    IsIso ((homologyAugmentation b p).f n) := by
  cases n with
  | zero =>
      have h : (homologyAugmentation b p).f 0 = homologyMap (augmentation b) p :=
        ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _
      have hMap : IsIso (homologyMap (augmentation b) p) := by
        change IsIso ((homologyFunctor C (ComplexShape.down ℤ) p).map (augmentation b))
        infer_instance
      exact h.symm ▸ hMap
  | succ n =>
      have hSource : IsZero ((hHomologyCx (bicomplex b) p).X (n + 1)) :=
        (homologyFunctor C (ComplexShape.down ℤ) p).map_isZero
          (row_isZero b ((n + 1 : ℕ) : ℤ) (by omega))
      exact hSource.isIso
        (HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) 0
          ((original b).homology p) (n + 1) (by omega)) _

private def boundaryResolution (b p : ℤ) : ProjectiveResolution ((original b).boundaries p) where
  complex := hBoundaries (bicomplex b) p
  projective n := by
    letI : Module.Projective ℚ ((hBoundaries (bicomplex b) p).X n) := Module.Projective.of_free
    exact ModuleCat.projective_of_categoryTheory_projective _
  π := boundaryAugmentation b p
  quasiIso := by
    let _ : ∀ n : ℕ, IsIso ((boundaryAugmentation b p).f n) :=
      boundaryAugmentation_component_isIso b p
    let _ : IsIso (boundaryAugmentation b p) := HomologicalComplex.Hom.isIso_of_components _
    infer_instance

private def homologyResolution (b p : ℤ) : ProjectiveResolution ((original b).homology p) where
  complex := hHomologyCx (bicomplex b) p
  projective n := by
    letI : Module.Projective ℚ ((hHomologyCx (bicomplex b) p).X n) := Module.Projective.of_free
    exact ModuleCat.projective_of_categoryTheory_projective _
  π := homologyAugmentation b p
  quasiIso := by
    let _ : ∀ n : ℕ, IsIso ((homologyAugmentation b p).f n) :=
      homologyAugmentation_component_isIso b p
    let _ : IsIso (homologyAugmentation b p) := HomologicalComplex.Hom.isIso_of_components _
    infer_instance

private def model (b : ℤ) : CartanEilenbergResolutionInt (original b) where
  bicomplex := bicomplex b
  vanishes p q hq := cell_isZero b p q (by omega)
  col_zero p hp q := by
    by_cases hq : q = 0
    · subst q
      rw [IsZero.iff_id_eq_zero]
      let e : ((bicomplex b).X p).X 0 ≅ (original b).X p :=
        (HomologicalComplex.eval C (ComplexShape.down ℤ) p).mapIso (augmentationIso b)
      apply (cancel_mono e.hom).1
      exact (Category.id_comp e.hom).trans
        ((hp.eq_of_tgt e.hom 0).trans
          (zero_comp : (0 : ((bicomplex b).X p).X 0 ⟶ _) ≫ e.hom = 0).symm)
    · exact cell_isZero b p q hq
  projective p q := by
    letI : Module.Projective ℚ (((bicomplex b).X p).X q) := Module.Projective.of_free
    exact ModuleCat.projective_of_categoryTheory_projective _
  aug := augmentation b
  aug_vertical_zero p := by
    change ((bicomplex b).flip.d 1 0).f p ≫ (augmentation b).f p = 0
    rw [vertical_zero, HomologicalComplex.zero_f, zero_comp]
  boundariesAug := boundaryAugmentation b
  homologyAug := homologyAugmentation b
  boundaries_aug_zero p := ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _
  homology_aug_zero p := ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _
  boundaries_resolution p := ⟨boundaryResolution b p, rfl, rfl⟩
  homology_resolution p := ⟨homologyResolution b p, rfl, rfl⟩

example : originalNat.d 1 0 = 𝟙 V := by rfl

example : IsZero ((original (-3)).X (-4)) := original_zero_below (-3) (-4) (by omega)

example : ¬ IsZero ((original (-3)).X (-3)) := by
  intro h
  let e := originalAtBoundIso (-3)
  have hz : e.inv = 0 := h.eq_of_tgt _ _
  have hV : (𝟙 V) = 0 := by
    rw [← e.inv_hom_id, hz, zero_comp]
  have hv := congrArg (fun f : V ⟶ V => f.hom (1 : ℚ)) hV
  norm_num at hv

example : QuasiIso (model (-3)).totalAugmentation :=
  (model (-3)).quasiIso_totalAugmentation_of_termwise_bound (-3) (original_zero_below (-3))

example : QuasiIso (model 4).totalAugmentation :=
  (model 4).quasiIso_totalAugmentation_of_termwise_bound 4 (original_zero_below 4)

/-- Both differentials of this actual infinite first-quadrant grid are nonzero.
Horizontal degree one maps identically to degree zero, as does vertical degree one. -/
private def gridNat : HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ) :=
  ChainComplex.of (fun _ => originalNat)
    (fun n => if n = 0 then 𝟙 originalNat else 0)
    (fun n => by
      change (if n + 1 = 0 then 𝟙 originalNat else 0) ≫
        (if n = 0 then 𝟙 originalNat else 0) = 0
      rw [if_neg (by omega), zero_comp])

private def gridNatRows :
    HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℤ) :=
  ((ComplexShape.embeddingDownNatToInt.extendFunctor C).mapHomologicalComplex
    (ComplexShape.down ℕ)).obj gridNat

private def grid (b : ℤ) :
    HomologicalComplex₂ C (ComplexShape.down ℤ) (ComplexShape.down ℤ) :=
  gridNatRows.extend (ComplexShape.embeddingDownNatToIntShift b)

private theorem grid_zero_below (b p q : ℤ) (hp : p < b) :
    IsZero (((grid b).X p).X q) :=
  (HomologicalComplex.eval C (ComplexShape.down ℤ) q).map_isZero
    (HomologicalComplex.isZero_extendDownNatToIntShift_X_lt gridNatRows b p hp)

private def gridCellIso (b : ℤ) (p q : ℕ) : ((grid b).X (b + p)).X (q : ℤ) ≅ V :=
  (HomologicalComplex.eval C (ComplexShape.down ℤ) (q : ℤ)).mapIso
      (gridNatRows.extendXIso (ComplexShape.embeddingDownNatToIntShift b) rfl) ≪≫
    originalNat.extendXIso ComplexShape.embeddingDownNatToInt rfl

private theorem grid_zero_negative_resolution (b p q : ℤ) (hq : q < 0) :
    IsZero (((grid b).X p).X q) := by
  by_cases hp : p < b
  · exact grid_zero_below b p q hp
  let n := (p - b).toNat
  have hn : b + (n : ℤ) = p := by omega
  let e : ((grid b).X p).X q ≅
      (originalNat.extend ComplexShape.embeddingDownNatToInt).X q :=
    (HomologicalComplex.eval C (ComplexShape.down ℤ) q).mapIso
      (gridNatRows.extendXIso (ComplexShape.embeddingDownNatToIntShift b) hn)
  have hTarget : IsZero ((originalNat.extend ComplexShape.embeddingDownNatToInt).X q) :=
    originalNat.isZero_extend_X ComplexShape.embeddingDownNatToInt q (by
      intro k hk
      change (k : ℤ) = q at hk
      omega)
  rw [IsZero.iff_id_eq_zero]
  apply (cancel_mono e.hom).1
  rw [Category.id_comp, zero_comp]
  exact hTarget.eq_of_tgt _ _

/-- The input coordinate is chosen from the actual grid before any total comparison. -/
private def gridNatInput :
    V ⟶ (((boundedSignedBicomplexFunctor (-3)).obj (grid (-3))).total
      (ComplexShape.down ℕ)).X 2 :=
  (gridCellIso (-3) 1 1).inv ≫
    ((boundedSignedBicomplexFunctor (-3)).obj (grid (-3))).ιTotal
      (ComplexShape.down ℕ) 1 1 2 rfl

example : gridNat.d 1 0 = 𝟙 originalNat := by rfl

example : (gridNat.X 0).d 1 0 = 𝟙 V := by rfl

example : IsZero (((grid (-3)).X (-4)).X 1) := grid_zero_below (-3) (-4) 1 (by omega)

example : IsZero (((grid (-3)).X 1).X (-1)) :=
  grid_zero_negative_resolution (-3) 1 (-1) (by omega)

example : gridNatInput ≫ boundedTotalXMap (grid (-3)) (-3) 2 =
    (gridCellIso (-3) 1 1).inv ≫
      (grid (-3)).ιTotal (ComplexShape.down ℤ) (-2) 1 (-1) rfl := by
  unfold gridNatInput
  rw [Category.assoc, ι_boundedTotalXMap]

example :
    ((((boundedSignedBicomplexFunctor (-3)).obj (grid (-3))).total
      (ComplexShape.down ℕ)).extend (ComplexShape.embeddingDownNatToIntShift (-3))) ≅
      (grid (-3)).total (ComplexShape.down ℤ) :=
  boundedTotalIso (grid (-3)) (-3) (grid_zero_below (-3))
    (grid_zero_negative_resolution (-3))

example :
    ((HomologicalComplex.differentialUnitFunctorNat C ((ComplexShape.down ℤ).ε (-3))).obj
      originalNat).d 1 0 = (-1 : ℤˣ) • (𝟙 V) := by
  change (ComplexShape.down ℤ).ε (-3) • (𝟙 V) = (-1 : ℤˣ) • (𝟙 V)
  norm_num [ComplexShape.ε_down_ℤ, Int.negOnePow_def]

private def gridMinusThreeRowIso :
    (grid (-3)).X (-3) ≅ originalNat.extend ComplexShape.embeddingDownNatToInt :=
  gridNatRows.extendXIso (ComplexShape.embeddingDownNatToIntShift (-3))
    (rfl : (ComplexShape.embeddingDownNatToIntShift (-3)).f (0 : ℕ) = (-3 : ℤ))

private theorem grid_vertical_decode :
    (gridCellIso (-3) 0 1).inv ≫ ((grid (-3)).X (-3)).d 1 0 ≫
      (gridCellIso (-3) 0 0).hom = 𝟙 V := by
  let e := gridMinusThreeRowIso
  let u₁ : (originalNat.extend ComplexShape.embeddingDownNatToInt).X (1 : ℤ) ≅ V :=
    originalNat.extendXIso ComplexShape.embeddingDownNatToInt
      (rfl : ComplexShape.embeddingDownNatToInt.f (1 : ℕ) = (1 : ℤ))
  let u₀ : (originalNat.extend ComplexShape.embeddingDownNatToInt).X (0 : ℤ) ≅ V :=
    originalNat.extendXIso ComplexShape.embeddingDownNatToInt
      (rfl : ComplexShape.embeddingDownNatToInt.f (0 : ℕ) = (0 : ℤ))
  change (u₁.inv ≫ e.inv.f 1) ≫ ((grid (-3)).X (-3)).d 1 0 ≫
    (e.hom.f 0 ≫ u₀.hom) = 𝟙 V
  have h₀ : e.inv.f 0 ≫ e.hom.f 0 = 𝟙 _ := by
    simpa only [HomologicalComplex.comp_f, HomologicalComplex.id_f] using
      HomologicalComplex.congr_hom e.inv_hom_id 0
  calc
    _ = u₁.inv ≫ ((e.inv.f 1 ≫ ((grid (-3)).X (-3)).d 1 0) ≫
        (e.hom.f 0 ≫ u₀.hom)) := by simp only [Category.assoc]
    _ = u₁.inv ≫ (((originalNat.extend ComplexShape.embeddingDownNatToInt).d 1 0 ≫
        e.inv.f 0) ≫ (e.hom.f 0 ≫ u₀.hom)) := by rw [e.inv.comm 1 0]
    _ = u₁.inv ≫ (originalNat.extend ComplexShape.embeddingDownNatToInt).d 1 0 ≫
        u₀.hom := by
      simp only [Category.assoc]
      rw [← Category.assoc (e.inv.f 0) (e.hom.f 0) u₀.hom, h₀, Category.id_comp]
    _ = 𝟙 V := by
      rw [originalNat.extend_d_eq ComplexShape.embeddingDownNatToInt rfl rfl]
      simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
      rfl

private def minusThreeDetector : ((grid (-3)).total (ComplexShape.down ℤ)).X (-3) ⟶ V :=
  (grid (-3)).totalDesc (c₁₂ := ComplexShape.down ℤ) (fun p q hpq =>
    if hq : q = 0 then
      ((grid (-3)).XXIsoOfEq _ _ _ (by
        change p + q = (-3 : ℤ) at hpq
        omega : p = (-3 : ℤ)) hq).hom ≫ (gridCellIso (-3) 0 0).hom
    else 0)

private theorem ι_minusThreeDetector :
    (grid (-3)).ιTotal (ComplexShape.down ℤ) (-3) 0 (-3) rfl ≫ minusThreeDetector =
      (gridCellIso (-3) 0 0).hom := by
  unfold minusThreeDetector
  rw [HomologicalComplex₂.ι_totalDesc]
  simp only [dite_eq_left rfl, HomologicalComplex₂.XXIsoOfEq_rfl,
    Iso.refl_hom, Category.id_comp]

/-- Place the rational unit through an actual coordinate injection before the total comparison. -/
private def verticalInput : V ⟶ ((grid (-3)).total (ComplexShape.down ℤ)).X (-2) :=
  (gridCellIso (-3) 0 1).inv ≫
    (grid (-3)).ιTotal (ComplexShape.down ℤ) (-3) 1 (-2) rfl

private theorem vertical_total_decode :
    verticalInput ≫ ((grid (-3)).total (ComplexShape.down ℤ)).d (-2) (-3) ≫
      minusThreeDetector = (-1 : ℤˣ) • (𝟙 V) := by
  let K := grid (-3)
  have h₁ : K.d₁ (ComplexShape.down ℤ) (-3) 1 (-3) = 0 := by
    have hd : (K.d (-3) (-4)).f 1 = 0 :=
      (grid_zero_below (-3) (-4) 1 (by omega)).eq_of_tgt _ _
    rw [K.d₁_eq' (ComplexShape.down ℤ) (ComplexShape.down_mk (-3 : ℤ) (-4) rfl) 1 (-3),
      hd, zero_comp, smul_zero]
  unfold verticalInput
  calc
    _ = (gridCellIso (-3) 0 1).inv ≫
        (((K.ιTotal (ComplexShape.down ℤ) (-3) 1 (-2) rfl) ≫
          (K.D₁ (ComplexShape.down ℤ) (-2) (-3) +
            K.D₂ (ComplexShape.down ℤ) (-2) (-3))) ≫ minusThreeDetector) := by
      simp only [HomologicalComplex₂.total_d, Category.assoc]
    _ = (gridCellIso (-3) 0 1).inv ≫
        ((K.d₁ (ComplexShape.down ℤ) (-3) 1 (-3) +
          K.d₂ (ComplexShape.down ℤ) (-3) 1 (-3)) ≫ minusThreeDetector) := by
      rw [Preadditive.comp_add, K.ι_D₁, K.ι_D₂]
    _ = (gridCellIso (-3) 0 1).inv ≫
        ((ComplexShape.down ℤ).ε (-3) • (((K.X (-3)).d 1 0) ≫
          K.ιTotal (ComplexShape.down ℤ) (-3) 0 (-3) rfl) ≫ minusThreeDetector) := by
      rw [h₁, zero_add, K.d₂_eq (ComplexShape.down ℤ) (-3)
        (ComplexShape.down_mk (1 : ℤ) 0 rfl) (-3) rfl]
    _ = (ComplexShape.down ℤ).ε (-3) •
        ((gridCellIso (-3) 0 1).inv ≫ (K.X (-3)).d 1 0 ≫
          (gridCellIso (-3) 0 0).hom) := by
      rw [Linear.units_smul_comp, Category.assoc, ι_minusThreeDetector,
        Linear.comp_units_smul]
    _ = (-1 : ℤˣ) • (𝟙 V) := by
      rw [grid_vertical_decode]
      norm_num [ComplexShape.ε_down_ℤ, Int.negOnePow_def]

example : (verticalInput ≫ ((grid (-3)).total (ComplexShape.down ℤ)).d (-2) (-3) ≫
    minusThreeDetector).hom (1 : ℚ) = (-1 : ℚ) := by
  rw [vertical_total_decode]
  norm_num

private def cornerInput : V ⟶ ((grid (-3)).total (ComplexShape.down ℤ)).X (-1) :=
  (gridCellIso (-3) 1 1).inv ≫
    (grid (-3)).ιTotal (ComplexShape.down ℤ) (-2) 1 (-1) rfl

example : cornerInput ≫ ((grid (-3)).total (ComplexShape.down ℤ)).d (-1) (-2) ≫
    ((grid (-3)).total (ComplexShape.down ℤ)).d (-2) (-3) ≫ minusThreeDetector = 0 := by
  rw [← Category.assoc
    (((grid (-3)).total (ComplexShape.down ℤ)).d (-1) (-2))
    (((grid (-3)).total (ComplexShape.down ℤ)).d (-2) (-3)) minusThreeDetector,
    HomologicalComplex.d_comp_d, zero_comp, comp_zero]

#print axioms CategoryTheory.CartanEilenbergResolutionInt.quasiIso_totalAugmentation_of_termwise_bound
#print axioms CochainComplex.InjectiveCartanEilenbergResolutionInt.quasiIso_productTotalAugmentation_of_termwise_bound
#print axioms CategoryTheory.CartanEilenbergResolutionInt.boundedTotalIso_hom_naturality
#print axioms CategoryTheory.CartanEilenbergResolutionInt.boundedTotalXMap_comm
#print axioms CategoryTheory.CartanEilenbergResolutionInt.boundedTotalIso
#print axioms vertical_total_decode

end MathlibExtTest.CartanEilenbergIntTotalAugmentation
