/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

import MathlibExt.Algebra.Homology.ChainGradedPairingPositiveQuotient
import MathlibExt.Algebra.Homology.ChainGradedPairingFirstPositive
import MathlibExt.Algebra.Homology.ChainGradedPairingFirstPositiveImages
import MathlibExt.Algebra.Homology.ChainGradedPairingPositivePostcomp
import MathlibExt.Algebra.Homology.SplitHomotopyKernel
import MathlibExt.AlgebraicTopology.AlternatingSingleTotal
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.CategoryTheory.Functor.Const
import MathlibExt.Algebra.Category.ModuleCat.Monoidal.Universe
import Mathlib.Algebra.Homology.Single
import Mathlib.Data.ZMod.Basic
public meta import Mathlib.Tactic.NormNum
public meta import Lean.Elab.Tactic.Omega

/-!
# Positive pairing quotients over the ring of six elements

Both source complexes have the lifted regular module of ZMod 6 in degree
one, and the target has that module in degree two. The pairing is twice
tensor multiplication. Its degree-two image is 2R, its kernel contains the
nonzero tensor represented by 3 ⊗ 1, and the quotient class of 1 survives.

The smart-positive cokernel, strict-positive cokernel and component-image
quotient give the same nonzero class through their canonical projection
comparisons. Multiplication by 3 detects it. The scalar-five
morphism is nonidentity on the target and acts as identity on this quotient.
Additional controls below distinguish first-positive degree-zero second factors,
postcomposition with a changed quotient value, actual kernel contractions and
the alternating single-row total comparison.
The scalar ring is in Type 0 and the coefficient modules are in Type 1.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open HomologicalComplex.ChainGradedPairing
open scoped TensorProduct MonoidalCategory ModuleCat.UniverseTensor

namespace PositivePairingQuotientComparisonTests

private abbrev R := ZMod 6
private abbrev U := ULift.{1} R
private abbrev C := ModuleCat.{1} R
private abbrev shape := ComplexShape.down ℕ

local instance : MonoidalCategoryStruct C :=
  ModuleCat.UniverseTensor.tensorStructure.{0, 1} (R := R)

local instance : MonoidalCategory C :=
  ModuleCat.UniverseTensor.monoidalCategory.{0, 1} (R := R)

local instance : MonoidalPreadditive C :=
  ModuleCat.UniverseTensor.monoidalPreadditive.{0, 1} (R := R)

private abbrev coefficient : C := ModuleCat.of R U

private def source : ChainComplex C ℕ :=
  (HomologicalComplex.single C shape 1).obj coefficient

private def target : ChainComplex C ℕ :=
  (HomologicalComplex.single C shape 2).obj coefficient

private def sourceCoordinate : source.X 1 ≅ coefficient :=
  HomologicalComplex.singleObjXSelf shape 1 coefficient

private def targetCoordinate : target.X 2 ≅ coefficient :=
  HomologicalComplex.singleObjXSelf shape 2 coefficient

private def sourceValue (r : R) : source.X 1 :=
  sourceCoordinate.inv.hom (ULift.up r : U)

private def targetValue (r : R) : target.X 2 :=
  targetCoordinate.inv.hom (ULift.up r : U)

private lemma sourceCoordinate_value (r : R) :
    sourceCoordinate.hom.hom (sourceValue r) = (ULift.up r : U) := by
  simpa only [sourceValue, ModuleCat.hom_comp, LinearMap.comp_apply,
    ModuleCat.hom_id, LinearMap.id_apply] using
    ConcreteCategory.congr_hom sourceCoordinate.inv_hom_id (ULift.up r : U)

private lemma targetCoordinate_value (r : R) :
    targetCoordinate.hom.hom (targetValue r) = (ULift.up r : U) := by
  simpa only [targetValue, ModuleCat.hom_comp, LinearMap.comp_apply,
    ModuleCat.hom_id, LinearMap.id_apply] using
    ConcreteCategory.congr_hom targetCoordinate.inv_hom_id (ULift.up r : U)

private lemma sourceValue_surjective : Function.Surjective sourceValue := by
  intro x
  refine ⟨(sourceCoordinate.hom.hom x).down, ?_⟩
  change sourceCoordinate.inv.hom
    (ULift.up ((sourceCoordinate.hom.hom x).down)) = x
  exact ConcreteCategory.congr_hom sourceCoordinate.hom_inv_id x

private lemma targetValue_ne_zero {r : R} (hr : r ≠ 0) :
    targetValue r ≠ 0 := by
  intro h
  have hh := congrArg targetCoordinate.hom.hom h
  rw [targetCoordinate_value, map_zero] at hh
  exact hr (congrArg ULift.down hh)

private lemma targetValue_injective : Function.Injective targetValue := by
  intro r s h
  have hh := congrArg targetCoordinate.hom.hom h
  rw [targetCoordinate_value, targetCoordinate_value] at hh
  exact congrArg ULift.down hh

@[simp] private lemma source_d (i j : ℕ) : source.d i j = 0 := rfl

private lemma tensor_d (n : ℕ) :
    (HomologicalComplex.tensorObj source source).d (n + 1) n = 0 := by
  apply HomologicalComplex.mapBifunctor.hom_ext
    (K₁ := source) (K₂ := source) (F := MonoidalCategory.curriedTensor C) (c := shape)
  intro p q h
  change ιTensorObj source source p q (n + 1) h ≫
      (HomologicalComplex.tensorObj source source).d (n + 1) n =
    ιTensorObj source source p q (n + 1) h ≫ 0
  rw [ιTensorObj_comp_d_down_nat source source p q n h]
  simp [source_d]

private def product (c : R) : coefficient ⊗ coefficient ⟶ coefficient :=
  ModuleCat.ofHom (c • (λ_ coefficient).hom.hom)

private lemma product_tmul (c r s : R) :
    (product c).hom ((ULift.up r : U) ⊗ₜ[R] (ULift.up s : U)) =
      (ULift.up (c * (r * s)) : U) := by
  change c • ((TensorProduct.lid R U)
    ((TensorProduct.congr (ULift.moduleEquiv : U ≃ₗ[R] R)
      (LinearEquiv.refl R U)) ((ULift.up r : U) ⊗ₜ[R] (ULift.up s : U)))) = _
  rw [TensorProduct.congr_tmul, TensorProduct.lid_tmul]
  rfl

private def component (c : R) (p q : ℕ) (_h : p + q = 2) :
    source.X p ⊗ source.X q ⟶ coefficient :=
  if hp : p = 1 then
    if hq : q = 1 then
      ((HomologicalComplex.singleObjXIsoOfEq shape 1 coefficient p hp).hom ⊗ₘ
        (HomologicalComplex.singleObjXIsoOfEq shape 1 coefficient q hq).hom) ≫ product c
    else 0
  else 0

private def totalComponent (c : R) :
    (HomologicalComplex.tensorObj source source).X 2 ⟶ coefficient :=
  HomologicalComplex.mapBifunctorDesc
    (K₁ := source) (K₂ := source) (F := MonoidalCategory.curriedTensor C) (c := shape) (component c)

private def pairing (c : R) : ChainGradedPairing source source target :=
  HomologicalComplex.mkHomToSingle (totalComponent c) (by
    intro i hi
    change 2 + 1 = i at hi
    subst i
    rw [tensor_d, zero_comp])

private lemma pairing_pairAt (c : R) (p q : ℕ) (h : p + q = 2) :
    pairAt (pairing c) p q 2 h = component c p q h ≫ targetCoordinate.inv := by
  rw [pairAt, pairing, HomologicalComplex.mkHomToSingle_f]
  change ιMapBifunctor source source (MonoidalCategory.curriedTensor C) shape p q 2 h ≫
      (totalComponent c ≫ targetCoordinate.inv) = _
  rw [← Category.assoc, totalComponent, HomologicalComplex.ι_mapBifunctorDesc]

private lemma pairing_pairAt_one (c : R) :
    pairAt (pairing c) 1 1 2 rfl =
      (MonoidalCategory.tensorIso sourceCoordinate sourceCoordinate).hom ≫
        product c ≫ targetCoordinate.inv := by
  rw [pairing_pairAt]
  simp only [component, dite_eq_left rfl]
  rfl

private lemma pairing_pairAt_value (c r s : R) :
    (pairAt (pairing c) 1 1 2 rfl).hom
        (sourceValue r ⊗ₜ[R] sourceValue s) = targetValue (c * (r * s)) := by
  rw [pairing_pairAt_one]
  change targetCoordinate.inv.hom
      ((product c).hom (TensorProduct.map sourceCoordinate.hom.hom
        sourceCoordinate.hom.hom (sourceValue r ⊗ₜ[R] sourceValue s))) = _
  rw [TensorProduct.map_tmul, sourceCoordinate_value, sourceCoordinate_value,
    product_tmul]
  rfl

private def tensorValue (r s : R) :
    (HomologicalComplex.tensorObj source source).X 2 :=
  (ιTensorObj source source 1 1 2 rfl).hom (sourceValue r ⊗ₜ[R] sourceValue s)

private lemma pairing_value (c r s : R) :
    ((pairing c).f 2).hom (tensorValue r s) = targetValue (c * (r * s)) := by
  change (pairAt (pairing c) 1 1 2 rfl).hom
    (sourceValue r ⊗ₜ[R] sourceValue s) = _
  exact pairing_pairAt_value c r s

private def pairCoordinate : source.X 1 ⊗ source.X 1 ≅ target.X 2 :=
  MonoidalCategory.tensorIso sourceCoordinate sourceCoordinate ≪≫
    (λ_ coefficient) ≪≫ targetCoordinate.symm

private def scale (c : R) : target.X 2 →ₗ[R] target.X 2 :=
  c • LinearMap.id

private lemma scale_value (c r : R) :
    scale c (targetValue r) = targetValue (c * r) := by
  change c • targetCoordinate.inv.hom (ULift.up r : U) =
    targetCoordinate.inv.hom (ULift.up (c * r) : U)
  rw [← map_smul]
  rfl

private lemma pairing_pairAt_scale (c : R) :
    (pairAt (pairing c) 1 1 2 rfl).hom =
      (scale c).comp pairCoordinate.hom.hom := by
  rw [pairing_pairAt_one]
  change targetCoordinate.inv.hom.comp
      ((c • (λ_ coefficient).hom.hom).comp
        (MonoidalCategory.tensorIso sourceCoordinate sourceCoordinate).hom.hom) =
    (c • LinearMap.id).comp
      (targetCoordinate.inv.hom.comp ((λ_ coefficient).hom.hom.comp
        (MonoidalCategory.tensorIso sourceCoordinate sourceCoordinate).hom.hom))
  simp only [LinearMap.comp_smul, LinearMap.smul_comp, LinearMap.id_comp]

private lemma positiveImages_two :
    positiveImages (pairing 2) 2 =
      LinearMap.range (pairAt (pairing 2) 1 1 2 rfl).hom := by
  apply le_antisymm
  · rw [positiveImages]
    apply iSup_le
    rintro ⟨⟨p, q⟩, hp, hq, hn⟩
    have hp1 : p = 1 := by omega
    have hq1 : q = 1 := by omega
    subst p
    subst q
    exact le_rfl
  · rintro z ⟨x, rfl⟩
    exact pairAt_mem_positiveImages (pairing 2) 1 1 2 rfl
      (by decide) (by decide) x

private lemma relations_two :
    positiveImages (pairing 2) 2 = LinearMap.range (scale 2) := by
  rw [positiveImages_two, pairing_pairAt_scale]
  have hs : Function.Surjective pairCoordinate.hom.hom :=
    pairCoordinate.toLinearEquiv.surjective
  apply le_antisymm
  · rintro z ⟨x, hx⟩
    exact ⟨pairCoordinate.hom.hom x, hx⟩
  · rintro z ⟨y, hy⟩
    obtain ⟨x, hx⟩ := hs y
    refine ⟨x, ?_⟩
    rw [LinearMap.comp_apply, hx]
    exact hy

private abbrev inputBoundaryZero : source.d 1 0 = 0 := by rfl
private abbrev positiveEmbedding := ChainComplex.kernelTailEmbedding
private abbrev smartQuotient :=
  truncationQuotient positiveEmbedding (pairing 2)
private abbrev strictQuotient :=
  strictPositiveCokernel (pairing 2) inputBoundaryZero inputBoundaryZero
private abbrev imageQuotient :=
  positiveImageQuotient (pairing 2) inputBoundaryZero inputBoundaryZero
private abbrev smartToStrict :=
  truncationQuotientIsoStrictPositiveCokernel (pairing 2) inputBoundaryZero inputBoundaryZero
private abbrev strictToImage :=
  strictPositiveCokernelIsoPositiveImageQuotient (pairing 2) inputBoundaryZero inputBoundaryZero
private abbrev smartToImage :=
  truncationQuotientIsoPositiveImageQuotient (pairing 2) inputBoundaryZero inputBoundaryZero

private def smartClass (r : R) : smartQuotient.X 2 :=
  ((truncationProjection positiveEmbedding (pairing 2)).f 2).hom (targetValue r)

private def strictClass (r : R) : strictQuotient.X 2 :=
  ((strictPositiveProjection (pairing 2) inputBoundaryZero inputBoundaryZero).f 2).hom
    (targetValue r)

private def imageClass (r : R) : imageQuotient.X 2 :=
  ((positiveImageProjection (pairing 2) inputBoundaryZero inputBoundaryZero).f 2).hom
    (targetValue r)

private lemma relation_le_kernel_three :
    positiveImages (pairing 2) 2 ≤ LinearMap.ker (scale 3) := by
  rw [relations_two]
  rintro z ⟨y, rfl⟩
  change (3 : R) • ((2 : R) • y) = 0
  rw [smul_smul]
  have h : (3 : R) * 2 = 0 := by decide
  rw [h, zero_smul]

private def detector : imageQuotient.X 2 →ₗ[R] target.X 2 :=
  (positiveImages (pairing 2) 2).liftQ (scale 3) relation_le_kernel_three

private lemma detector_imageClass (r : R) :
    detector (imageClass r) = targetValue (3 * r) := by
  have h := DFunLike.congr_fun
    (Submodule.liftQ_mkQ (positiveImages (pairing 2) 2)
      (scale 3) relation_le_kernel_three) (targetValue r)
  exact h.trans (scale_value 3 r)

private lemma imageClass_even (r : R) : imageClass (2 * r) = 0 := by
  have hx : targetValue (2 * r) ∈ positiveImages (pairing 2) 2 := by
    rw [relations_two]
    exact ⟨targetValue r, scale_value 2 r⟩
  have hk : targetValue (2 * r) ∈
      LinearMap.ker (positiveImages (pairing 2) 2).mkQ := by
    rw [Submodule.ker_mkQ]
    exact hx
  exact hk

private lemma imageClass_one_ne_zero : imageClass 1 ≠ 0 := by
  intro h
  have hh := congrArg detector h
  rw [detector_imageClass, map_zero, mul_one] at hh
  exact targetValue_ne_zero (by decide : (3 : R) ≠ 0) hh

private lemma smart_strict_value (r : R) :
    (smartToStrict.hom.f 2).hom (smartClass r) = strictClass r := by
  have h := congrArg (fun f : target ⟶ strictQuotient => (f.f 2).hom (targetValue r))
    (truncationProjection_isoStrictPositive_hom (pairing 2) inputBoundaryZero inputBoundaryZero)
  simpa only [smartClass, strictClass, HomologicalComplex.comp_f,
    ModuleCat.hom_comp, LinearMap.comp_apply] using h

private lemma strict_image_value (r : R) :
    (strictToImage.hom.f 2).hom (strictClass r) = imageClass r := by
  have h := congrArg (fun f : target ⟶ imageQuotient => (f.f 2).hom (targetValue r))
    (strictPositiveProjection_isoPositiveImage_hom (pairing 2)
      inputBoundaryZero inputBoundaryZero)
  simpa only [strictClass, imageClass, HomologicalComplex.comp_f,
    ModuleCat.hom_comp, LinearMap.comp_apply] using h

private lemma smart_image_value (r : R) :
    (smartToImage.hom.f 2).hom (smartClass r) = imageClass r := by
  have h := congrArg (fun f : target ⟶ imageQuotient => (f.f 2).hom (targetValue r))
    (truncationProjection_isoPositiveImage_hom (pairing 2)
      inputBoundaryZero inputBoundaryZero)
  simpa only [smartClass, imageClass, HomologicalComplex.comp_f,
    ModuleCat.hom_comp, LinearMap.comp_apply] using h

private lemma image_strict_value (r : R) :
    (strictToImage.inv.f 2).hom (imageClass r) = strictClass r := by
  have h := congrArg (fun f : target ⟶ strictQuotient => (f.f 2).hom (targetValue r))
    (positiveImageProjection_isoStrictPositive_inv (pairing 2)
      inputBoundaryZero inputBoundaryZero)
  simpa only [strictClass, imageClass, HomologicalComplex.comp_f,
    ModuleCat.hom_comp, LinearMap.comp_apply] using h

private lemma strict_smart_value (r : R) :
    (smartToStrict.inv.f 2).hom (strictClass r) = smartClass r := by
  have h := congrArg (fun f : target ⟶ smartQuotient => (f.f 2).hom (targetValue r))
    (strictPositiveProjection_isoTruncation_inv (pairing 2)
      inputBoundaryZero inputBoundaryZero)
  simpa only [smartClass, strictClass, HomologicalComplex.comp_f,
    ModuleCat.hom_comp, LinearMap.comp_apply] using h

private lemma strictClass_one_ne_zero : strictClass 1 ≠ 0 := by
  intro h
  have hh := congrArg (strictToImage.hom.f 2).hom h
  rw [strict_image_value, map_zero] at hh
  exact imageClass_one_ne_zero hh

private lemma smartClass_one_ne_zero : smartClass 1 ≠ 0 := by
  intro h
  have hh := congrArg (smartToImage.hom.f 2).hom h
  rw [smart_image_value, map_zero] at hh
  exact imageClass_one_ne_zero hh

private lemma strictClass_two_zero : strictClass 2 = 0 := by
  have h := image_strict_value 2
  have hz : imageClass 2 = 0 := by simpa using imageClass_even 1
  rw [hz, map_zero] at h
  exact h.symm

private lemma smartClass_two_zero : smartClass 2 = 0 := by
  have h := strict_smart_value 2
  rw [strictClass_two_zero, map_zero] at h
  exact h.symm

private def sourceFive : source ⟶ source :=
  (HomologicalComplex.single C shape 1).map
    (ModuleCat.ofHom ((5 : R) • (LinearMap.id : U →ₗ[R] U)))

private def targetFive : target ⟶ target :=
  (HomologicalComplex.single C shape 2).map
    (ModuleCat.ofHom ((5 : R) • (LinearMap.id : U →ₗ[R] U)))

private lemma sourceFive_value (r : R) :
    (sourceFive.f 1).hom (sourceValue r) = sourceValue (5 * r) := by
  rw [sourceFive, HomologicalComplex.single_map_f_self]
  change sourceCoordinate.inv.hom
    ((5 : R) • sourceCoordinate.hom.hom (sourceValue r)) = _
  rw [sourceCoordinate_value]
  rfl

private lemma targetFive_value (r : R) :
    (targetFive.f 2).hom (targetValue r) = targetValue (5 * r) := by
  rw [targetFive, HomologicalComplex.single_map_f_self]
  change targetCoordinate.inv.hom
    ((5 : R) • targetCoordinate.hom.hom (targetValue r)) = _
  rw [targetCoordinate_value]
  rfl

private lemma pairing_five :
    tensorHom sourceFive (𝟙 source) ≫ pairing 2 = pairing 2 ≫ targetFive := by
  apply HomologicalComplex.to_single_hom_ext
  apply HomologicalComplex.mapBifunctor.hom_ext
    (K₁ := source) (K₂ := source) (F := MonoidalCategory.curriedTensor C) (c := shape)
  intro p q h
  change ιTensorObj source source p q 2 h ≫
      ((tensorHom sourceFive (𝟙 source)).f 2 ≫ (pairing 2).f 2) =
    ιTensorObj source source p q 2 h ≫
      ((pairing 2).f 2 ≫ targetFive.f 2)
  have hι : ιTensorObj source source p q 2 h ≫
      (tensorHom sourceFive (𝟙 source)).f 2 =
      (sourceFive.f p ⊗ₘ 𝟙 (source.X q)) ≫
        ιTensorObj source source p q 2 h := by
    simpa only [HomologicalComplex.tensorHom, HomologicalComplex.ιTensorObj,
      HomologicalComplex.id_f, CategoryTheory.MonoidalCategory.tensorHom_def_assoc] using!
      HomologicalComplex.ι_mapBifunctorMap sourceFive (𝟙 source)
        (CategoryTheory.MonoidalCategory.curriedTensor C) shape p q 2 h
  rw [← Category.assoc, hι, Category.assoc]
  change (sourceFive.f p ⊗ₘ 𝟙 (source.X q)) ≫
      pairAt (pairing 2) p q 2 h =
    pairAt (pairing 2) p q 2 h ≫ targetFive.f 2
  by_cases hp : p = 1
  · subst p
    by_cases hq : q = 1
    · subst q
      apply ModuleCat.hom_ext
      apply TensorProduct.ext
      apply LinearMap.ext
      intro x
      apply LinearMap.ext
      intro y
      obtain ⟨r, rfl⟩ := sourceValue_surjective x
      obtain ⟨s, rfl⟩ := sourceValue_surjective y
      change (pairAt (pairing 2) 1 1 2 rfl).hom
          (TensorProduct.map (sourceFive.f 1).hom LinearMap.id
            (sourceValue r ⊗ₜ[R] sourceValue s)) =
        (targetFive.f 2).hom
          ((pairAt (pairing 2) 1 1 2 rfl).hom (sourceValue r ⊗ₜ[R] sourceValue s))
      rw [TensorProduct.map_tmul, sourceFive_value, LinearMap.id_apply,
        pairing_pairAt_value, pairing_pairAt_value, targetFive_value]
      congr 1
      simp only [mul_assoc]
      exact mul_left_comm (2 : R) 5 (r * s)
    · simp [pairing_pairAt, component, hq]
  · simp [pairing_pairAt, component, hp]

private def imageMapFive : imageQuotient ⟶ imageQuotient :=
  positiveImageQuotientMap (pairing 2) inputBoundaryZero inputBoundaryZero
    (pairing 2) inputBoundaryZero inputBoundaryZero sourceFive (𝟙 source)
    targetFive pairing_five

private def smartMapFive : smartQuotient ⟶ smartQuotient :=
  truncationQuotientMap positiveEmbedding (pairing 2) (pairing 2)
    sourceFive (𝟙 source) targetFive pairing_five

private lemma imageMapFive_value (r : R) :
    (imageMapFive.f 2).hom (imageClass r) = imageClass (5 * r) := by
  have h := congrArg (fun f : target ⟶ imageQuotient => (f.f 2).hom (targetValue r))
    (positiveImageProjection_map (pairing 2) inputBoundaryZero inputBoundaryZero
      (pairing 2) inputBoundaryZero inputBoundaryZero sourceFive (𝟙 source)
      targetFive pairing_five)
  change (imageMapFive.f 2).hom (imageClass r) =
    ((positiveImageProjection (pairing 2) inputBoundaryZero inputBoundaryZero).f 2).hom
      ((targetFive.f 2).hom (targetValue r)) at h
  rw [targetFive_value] at h
  exact h

private lemma imageClass_five : imageClass 5 = imageClass 1 := by
  apply sub_eq_zero.mp
  change ((positiveImageProjection (pairing 2) inputBoundaryZero inputBoundaryZero).f 2).hom
      (targetValue 5) -
    ((positiveImageProjection (pairing 2) inputBoundaryZero inputBoundaryZero).f 2).hom
      (targetValue 1) = 0
  rw [← map_sub]
  have hv : targetValue 5 - targetValue 1 = targetValue (5 - 1) := by
    change targetCoordinate.inv.hom (ULift.up (5 : R)) -
      targetCoordinate.inv.hom (ULift.up (1 : R)) =
        targetCoordinate.inv.hom (ULift.up ((5 : R) - 1))
    rw [← map_sub]
    rfl
  rw [hv]
  have h : (5 : R) - 1 = 2 * 2 := by decide
  rw [h]
  exact imageClass_even 2

example :
    ((pairing 2).f 2).hom (tensorValue 1 1) = targetValue 2 ∧
      targetValue 2 ≠ 0 := by
  constructor
  · simpa using pairing_value 2 1 1
  · exact targetValue_ne_zero (by decide)

example :
    tensorValue 3 1 ≠ 0 ∧ ((pairing 2).f 2).hom (tensorValue 3 1) = 0 := by
  constructor
  · intro h
    have hh := congrArg ((pairing 1).f 2).hom h
    rw [pairing_value, map_zero, one_mul, mul_one] at hh
    exact targetValue_ne_zero (by decide : (3 : R) ≠ 0) hh
  · have h : (2 : R) * (3 * 1) = 0 := by decide
    rw [pairing_value, h]
    change targetCoordinate.inv.hom (0 : U) = 0
    exact map_zero _

example :
    LinearMap.range ((strictPositivePairing (pairing 2)
      inputBoundaryZero inputBoundaryZero).f 2).hom =
      LinearMap.range (scale 2) := by
  rw [range_strictPositivePairing, relations_two]

example :
    detector (imageClass 1) = targetValue 3 ∧ detector (imageClass 1) ≠ 0 := by
  constructor
  · simpa using detector_imageClass 1
  · rw [detector_imageClass, mul_one]
    exact targetValue_ne_zero (by decide)

example : imageClass 1 ≠ 0 ∧ imageClass 2 = 0 := by
  exact ⟨imageClass_one_ne_zero, by simpa using imageClass_even 1⟩

example : (smartToStrict.hom.f 2).hom (smartClass 1) = strictClass 1 :=
  smart_strict_value 1

example : (strictToImage.hom.f 2).hom (strictClass 1) = imageClass 1 :=
  strict_image_value 1

example :
    (smartToImage.hom.f 2).hom (smartClass 1) = imageClass 1 ∧
      (strictToImage.hom.f 2).hom
        ((smartToStrict.hom.f 2).hom (smartClass 1)) = imageClass 1 := by
  exact ⟨smart_image_value 1, by rw [smart_strict_value, strict_image_value]⟩

example : (strictToImage.inv.f 2).hom (imageClass 1) = strictClass 1 :=
  image_strict_value 1

example : (smartToStrict.inv.f 2).hom (strictClass 1) = smartClass 1 :=
  strict_smart_value 1

example : smartClass 1 ≠ 0 ∧ strictClass 1 ≠ 0 ∧ imageClass 1 ≠ 0 :=
  ⟨smartClass_one_ne_zero, strictClass_one_ne_zero, imageClass_one_ne_zero⟩

example : smartClass 2 = 0 ∧ strictClass 2 = 0 ∧ imageClass 2 = 0 :=
  ⟨smartClass_two_zero, strictClass_two_zero, by simpa using imageClass_even 1⟩

example :
    (smartToImage.hom.f 2).hom ((smartMapFive.f 2).hom (smartClass 1)) = imageClass 1 ∧
      (imageMapFive.f 2).hom (imageClass 1) = imageClass 1 ∧
      (targetFive.f 2).hom (targetValue 1) ≠ targetValue 1 := by
  have h := congrArg
    (fun f : smartQuotient ⟶ imageQuotient => (f.f 2).hom (smartClass 1))
    (truncationQuotientIsoPositiveImageQuotient_naturality
      (pairing 2) inputBoundaryZero inputBoundaryZero
      (pairing 2) inputBoundaryZero inputBoundaryZero
      sourceFive (𝟙 source) targetFive pairing_five)
  have himage : (imageMapFive.f 2).hom (imageClass 1) = imageClass 1 := by
    rw [imageMapFive_value, mul_one, imageClass_five]
  refine ⟨?_, himage, ?_⟩
  · change (smartToImage.hom.f 2).hom ((smartMapFive.f 2).hom (smartClass 1)) =
      (imageMapFive.f 2).hom ((smartToImage.hom.f 2).hom (smartClass 1)) at h
    rw [smart_image_value, himage] at h
    exact h
  · rw [targetFive_value, mul_one]
    intro heq
    exact (by decide : (5 : R) ≠ 1) (targetValue_injective heq)

namespace FirstPositiveCorner

private def rightFactor : ChainComplex C ℕ :=
  (HomologicalComplex.single C shape 0).obj coefficient

private def rightCoordinate : rightFactor.X 0 ≅ coefficient :=
  HomologicalComplex.singleObjXSelf shape 0 coefficient

private def rightValue (r : R) : rightFactor.X 0 :=
  rightCoordinate.inv.hom (ULift.up r : U)

private lemma rightCoordinate_value (r : R) :
    rightCoordinate.hom.hom (rightValue r) = (ULift.up r : U) :=
  ModuleCat.hom_inv_apply rightCoordinate (ULift.up r : U)

private lemma right_d (i j : ℕ) : rightFactor.d i j = 0 := rfl

private lemma corner_tensor_d (n : ℕ) :
    (HomologicalComplex.tensorObj source rightFactor).d (n + 1) n = 0 := by
  apply HomologicalComplex.mapBifunctor.hom_ext
    (K₁ := source) (K₂ := rightFactor) (F := MonoidalCategory.curriedTensor C) (c := shape)
  intro p q h
  change ιTensorObj source rightFactor p q (n + 1) h ≫
      (HomologicalComplex.tensorObj source rightFactor).d (n + 1) n =
    ιTensorObj source rightFactor p q (n + 1) h ≫ 0
  rw [ιTensorObj_comp_d_down_nat source rightFactor p q n h]
  simp [source_d, right_d]

private def cornerComponent (p q : ℕ) (_h : p + q = 1) :
    source.X p ⊗ rightFactor.X q ⟶ coefficient :=
  if hp : p = 1 then
    if hq : q = 0 then
      ((HomologicalComplex.singleObjXIsoOfEq shape 1 coefficient p hp).hom ⊗ₘ
        (HomologicalComplex.singleObjXIsoOfEq shape 0 coefficient q hq).hom) ≫ product 1
    else 0
  else 0

private def cornerTotal : (HomologicalComplex.tensorObj source rightFactor).X 1 ⟶ coefficient :=
  HomologicalComplex.mapBifunctorDesc
    (K₁ := source) (K₂ := rightFactor) (F := MonoidalCategory.curriedTensor C) (c := shape)
    cornerComponent

private def corner : ChainGradedPairing source rightFactor source :=
  HomologicalComplex.mkHomToSingle cornerTotal (by
    intro i hi
    change 1 + 1 = i at hi
    subst i
    rw [corner_tensor_d, zero_comp])

private lemma corner_pairAt (p q : ℕ) (h : p + q = 1) :
    pairAt corner p q 1 h = cornerComponent p q h ≫ sourceCoordinate.inv := by
  rw [pairAt, corner, HomologicalComplex.mkHomToSingle_f]
  change ιMapBifunctor source rightFactor (MonoidalCategory.curriedTensor C) shape p q 1 h ≫
    (cornerTotal ≫ sourceCoordinate.inv) = _
  rw [← Category.assoc, cornerTotal, HomologicalComplex.ι_mapBifunctorDesc]

private lemma corner_value (r s : R) :
    (pairAt corner 1 0 1 rfl).hom (sourceValue r ⊗ₜ[R] rightValue s) = sourceValue (r * s) := by
  rw [corner_pairAt]
  simp only [cornerComponent, dite_eq_left rfl]
  change sourceCoordinate.inv.hom
      ((product 1).hom (TensorProduct.map sourceCoordinate.hom.hom rightCoordinate.hom.hom
        (sourceValue r ⊗ₜ[R] rightValue s))) = _
  rw [TensorProduct.map_tmul, sourceCoordinate_value, rightCoordinate_value, product_tmul,
    one_mul]
  rfl

private lemma first_images : firstPositiveImages corner 1 = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨r, rfl⟩ := sourceValue_surjective x
  have h := pairAt_mem_firstPositiveImages corner 1 0 1 rfl (by decide)
    (sourceValue r ⊗ₜ[R] rightValue 1)
  simpa only [corner_value, mul_one] using h

private lemma both_images : positiveImages corner 1 = ⊥ := by
  apply le_antisymm
  · rw [positiveImages]
    apply iSup_le
    rintro ⟨⟨p, q⟩, hp, hq, h⟩
    omega
  · exact bot_le

private abbrev rightBoundaryZero : rightFactor.d 1 0 = 0 := by rfl
private abbrev bothQuotient := positiveImageQuotient corner inputBoundaryZero rightBoundaryZero

private def bothClass (r : R) : bothQuotient.X 1 :=
  ((positiveImageProjection corner inputBoundaryZero rightBoundaryZero).f 1).hom (sourceValue r)

private def bothDetector : bothQuotient.X 1 →ₗ[R] source.X 1 :=
  (positiveImages corner 1).liftQ LinearMap.id (by rw [both_images]; exact bot_le)

private lemma bothDetector_class (r : R) : bothDetector (bothClass r) = sourceValue r :=
  DFunLike.congr_fun (Submodule.liftQ_mkQ (positiveImages corner 1) LinearMap.id
    (by rw [both_images]; exact bot_le)) (sourceValue r)

private lemma source_one_ne_zero : sourceValue 1 ≠ 0 := by
  intro h
  have hv := congrArg sourceCoordinate.hom.hom h
  rw [sourceCoordinate_value, map_zero] at hv
  exact (by decide : (1 : R) ≠ 0) (congrArg ULift.down hv)

example :
    (pairAt corner 1 0 1 rfl).hom (sourceValue 1 ⊗ₜ[R] rightValue 1) = sourceValue 1 ∧
      sourceValue 1 ≠ 0 :=
  ⟨by simpa only [mul_one] using corner_value 1 1, source_one_ne_zero⟩

example : firstPositiveImages corner 1 = ⊤ ∧ positiveImages corner 1 = ⊥ :=
  ⟨first_images, both_images⟩

example : LinearMap.range ((firstPositivePairing corner inputBoundaryZero).f 1).hom = ⊤ := by
  rw [range_firstPositivePairing, first_images]

example : ((firstPositiveProjection corner inputBoundaryZero).f 1).hom (sourceValue 1) = 0 := by
  have h := pairAt_comp_firstPositiveProjection corner inputBoundaryZero 1 0 1 rfl
    (by decide) (sourceValue 1 ⊗ₜ[R] rightValue 1)
  simpa only [corner_value, mul_one] using h

example : (firstPositiveProjection corner inputBoundaryZero).f 1 ≫
      (firstPositiveCokernelDegreeIso corner inputBoundaryZero 1).hom =
    ModuleCat.ofHom (firstPositiveImages corner 1).mkQ :=
  firstPositiveProjection_degreeIso corner inputBoundaryZero 1

example : bothDetector (bothClass 1) = sourceValue 1 ∧ bothClass 1 ≠ 0 := by
  refine ⟨bothDetector_class 1, ?_⟩
  intro h
  have hv := bothDetector_class 1
  rw [h, map_zero] at hv
  exact source_one_ne_zero hv.symm

example : ((strictPositiveProjection corner inputBoundaryZero rightBoundaryZero).f 1).hom
    (sourceValue 1) ≠ 0 := by
  intro hz
  let e := strictPositiveCokernelIsoPositiveImageQuotient
    corner inputBoundaryZero rightBoundaryZero
  have h := congrArg (fun f : source ⟶ bothQuotient => (f.f 1).hom (sourceValue 1))
    (strictPositiveProjection_isoPositiveImage_hom corner inputBoundaryZero rightBoundaryZero)
  change (e.hom.f 1).hom
    (((strictPositiveProjection corner inputBoundaryZero rightBoundaryZero).f 1).hom
      (sourceValue 1)) = bothClass 1 at h
  rw [hz, map_zero] at h
  have hv := congrArg bothDetector h
  rw [map_zero, bothDetector_class] at hv
  exact source_one_ne_zero hv.symm

end FirstPositiveCorner

namespace Postcomposition

private lemma targetValue_surjective : Function.Surjective targetValue := by
  intro x
  refine ⟨(targetCoordinate.hom.hom x).down, ?_⟩
  exact ModuleCat.hom_inv_apply targetCoordinate x

private def targetThree : target ⟶ target :=
  (HomologicalComplex.single C shape 2).map
    (ModuleCat.ofHom (X := coefficient) (Y := coefficient)
      ((3 : R) • (LinearMap.id : U →ₗ[R] U)))

private lemma targetThree_value (r : R) :
    (targetThree.f 2).hom (targetValue r) = targetValue (3 * r) := by
  rw [targetThree, HomologicalComplex.single_map_f_self]
  change targetCoordinate.inv.hom
    ((3 : R) • targetCoordinate.hom.hom (targetValue r)) = _
  rw [targetCoordinate_value]
  rfl

private abbrev postPairing := (pairing 2).postcomp targetThree

private lemma post_images : positiveImages postPairing 2 = ⊥ := by
  rw [positiveImages_postcomp, relations_two]
  apply le_antisymm
  · rintro z ⟨x, hx, rfl⟩
    obtain ⟨y, rfl⟩ := hx
    obtain ⟨r, rfl⟩ := targetValue_surjective y
    rw [Submodule.mem_bot, scale_value, targetThree_value]
    have h : (3 : R) * (2 * r) = 0 := by
      rw [← mul_assoc, show (3 : R) * 2 = 0 by decide, zero_mul]
    rw [h]
    exact targetCoordinate.inv.hom.map_zero
  · exact bot_le

private abbrev postQuotient := positiveImageQuotient postPairing inputBoundaryZero inputBoundaryZero
private abbrev postMap :=
  positiveImageQuotientPostcompMap (pairing 2) targetThree inputBoundaryZero inputBoundaryZero

private def postClass (r : R) : postQuotient.X 2 :=
  ((positiveImageProjection postPairing inputBoundaryZero inputBoundaryZero).f 2).hom
    (targetValue r)

private def postDetector : postQuotient.X 2 →ₗ[R] target.X 2 :=
  (positiveImages postPairing 2).liftQ LinearMap.id (by rw [post_images]; exact bot_le)

private lemma postDetector_class (r : R) : postDetector (postClass r) = targetValue r :=
  DFunLike.congr_fun (Submodule.liftQ_mkQ (positiveImages postPairing 2) LinearMap.id
    (by rw [post_images]; exact bot_le)) (targetValue r)

private lemma postMap_value (r : R) : (postMap.f 2).hom (imageClass r) = postClass (3 * r) := by
  have h := positiveImageQuotientPostcompMap_mk (pairing 2) targetThree
    inputBoundaryZero inputBoundaryZero 2 (targetValue r)
  change (postMap.f 2).hom (imageClass r) =
    ((positiveImageProjection postPairing inputBoundaryZero inputBoundaryZero).f 2).hom
      ((targetThree.f 2).hom (targetValue r)) at h
  rw [targetThree_value] at h
  exact h

private lemma postClass_three_ne_zero : postClass 3 ≠ 0 := by
  intro h
  have hv := postDetector_class 3
  rw [h, map_zero] at hv
  exact targetValue_ne_zero (by decide : (3 : R) ≠ 0) hv.symm

private lemma postClass_three_ne_one : postClass 3 ≠ postClass 1 := by
  intro h
  have hv := congrArg postDetector h
  rw [postDetector_class, postDetector_class] at hv
  exact (by decide : (3 : R) ≠ 1) (targetValue_injective hv)

private lemma post_compatible :
    tensorHom (𝟙 source) (𝟙 source) ≫ postPairing = pairing 2 ≫ targetThree := by
  simp only [HomologicalComplex.tensorHom,
    mapBifunctorMap_id (MonoidalCategory.curriedTensor C) shape, Category.id_comp, postcomp]

private abbrev postSmartMap := truncationQuotientMap positiveEmbedding (pairing 2)
  postPairing (𝟙 source) (𝟙 source) targetThree post_compatible
private abbrev postComparison :=
  truncationQuotientIsoPositiveImageQuotient postPairing inputBoundaryZero inputBoundaryZero

example : positiveImages postPairing 2 = ⊥ := post_images

example : (positiveImages postPairing 2).comap (targetThree.f 2).hom =
    positiveImages (pairing 2) 2 ⊔ LinearMap.ker (targetThree.f 2).hom :=
  comap_positiveImages_postcomp (pairing 2) targetThree 2

example : LinearMap.ker (postMap.f 2).hom =
    (LinearMap.ker (targetThree.f 2).hom).map (positiveImages (pairing 2) 2).mkQ :=
  ker_positiveImageQuotientPostcompMap (pairing 2) targetThree
    inputBoundaryZero inputBoundaryZero 2

example : positiveImageProjection (pairing 2) inputBoundaryZero inputBoundaryZero ≫ postMap =
    targetThree ≫ positiveImageProjection postPairing inputBoundaryZero inputBoundaryZero :=
  positiveImageQuotientPostcompMap_projection (pairing 2) targetThree
    inputBoundaryZero inputBoundaryZero

example : (postMap.f 2).hom (imageClass 1) = postClass 3 ∧ postClass 3 ≠ 0 ∧
    postClass 3 ≠ postClass 1 :=
  ⟨by simpa only [mul_one] using postMap_value 1,
    postClass_three_ne_zero, postClass_three_ne_one⟩

example : postDetector ((postMap.f 2).hom (imageClass 1)) = targetValue 3 := by
  rw [postMap_value, mul_one, postDetector_class]

example : (targetThree.f 2).hom (targetValue 2) = 0 ∧ targetValue 2 ≠ 0 := by
  refine ⟨?_, targetValue_ne_zero (by decide)⟩
  rw [targetThree_value, show (3 : R) * 2 = 0 by decide]
  exact targetCoordinate.inv.hom.map_zero

example :
    (postComparison.hom.f 2).hom ((postSmartMap.f 2).hom (smartClass 1)) = postClass 3 ∧
      postClass 3 ≠ postClass 1 := by
  have h := congrArg
    (fun f : smartQuotient ⟶ postQuotient => (f.f 2).hom (smartClass 1))
    (truncationQuotientIsoPositiveImageQuotient_naturality (pairing 2)
      inputBoundaryZero inputBoundaryZero postPairing inputBoundaryZero inputBoundaryZero
      (𝟙 source) (𝟙 source) targetThree post_compatible)
  change (postComparison.hom.f 2).hom ((postSmartMap.f 2).hom (smartClass 1)) =
    (postMap.f 2).hom ((smartToImage.hom.f 2).hom (smartClass 1)) at h
  rw [smart_image_value, postMap_value, mul_one] at h
  exact ⟨h, postClass_three_ne_one⟩

end Postcomposition

namespace KernelDisk

private def diskTerm : ℕ → C
  | 0 => coefficient
  | 1 => coefficient
  | _ => 0

private def diskDifferential : ∀ n : ℕ, diskTerm (n + 1) ⟶ diskTerm n
  | 0 => 𝟙 coefficient
  | _ => 0

private lemma disk_squared (n : ℕ) :
    diskDifferential (n + 1) ≫ diskDifferential n = 0 := by
  cases n <;> simp only [diskDifferential, zero_comp]

private abbrev disk := ChainComplex.of diskTerm diskDifferential disk_squared

private lemma disk_d_zero : disk.d 1 0 = 𝟙 coefficient :=
  ChainComplex.of_d diskTerm diskDifferential 0

private lemma disk_d_succ (n : ℕ) : disk.d (n + 2) (n + 1) = 0 :=
  ChainComplex.of_d diskTerm diskDifferential (n + 1)

private def diskSplit : Splitting disk := Splitting.ofEdgewise (by
  intro i j hij
  change j + 1 = i at hij
  subst i
  cases j with
  | zero =>
    refine ⟨𝟙 coefficient, ?_⟩
    rw [disk_d_zero]
    simp only [Category.id_comp]
  | succ j =>
    refine ⟨0, ?_⟩
    rw [disk_d_succ]
    simp only [zero_comp])

private theorem disk_acyclic : disk.Acyclic := by
  intro n
  cases n with
  | zero =>
    apply (disk.exactAt_iff' (i := 1) (j := 0) (k := 0) (by simp) (by simp)).mpr
    apply (disk.sc' 1 0 0).moduleCat_exact_iff.mpr
    intro x _
    refine ⟨x, ?_⟩
    change (disk.d 1 0).hom x = x
    rw [disk_d_zero]
    rfl
  | succ n =>
    cases n with
    | zero =>
      apply (disk.exactAt_iff' (i := 2) (j := 1) (k := 0) (by simp) (by simp)).mpr
      apply (disk.sc' 2 1 0).moduleCat_exact_iff.mpr
      intro x hx
      change (disk.d 1 0).hom x = 0 at hx
      rw [disk_d_zero] at hx
      refine ⟨0, ?_⟩
      change (disk.d 2 1).hom 0 = x
      exact (disk.d 2 1).hom.map_zero.trans hx.symm
    | succ n =>
      apply HomologicalComplex.ExactAt.of_isZero
      change IsZero (0 : C)
      exact isZero_zero C

private abbrev zeroComplex : ChainComplex C ℕ := 0
private def projection : disk ⟶ zeroComplex := 0
private def sectionMap : zeroComplex ⟶ disk := 0
private lemma section_projection : sectionMap ≫ projection = 𝟙 zeroComplex :=
  (isZero_zero (ChainComplex C ℕ)).eq_of_tgt _ _

private def ambientHomotopy : Homotopy (projection ≫ sectionMap) (𝟙 disk) :=
  (Homotopy.ofEq (by simp only [projection, sectionMap, zero_comp])).trans
    (diskSplit.contractingHomotopy disk_acyclic).symm

private abbrev actualKernel := kernel projection
private abbrev retract := splitHomotopyKernelRetraction projection sectionMap section_projection
private abbrev actualContraction :=
  splitHomotopyKernelContraction projection sectionMap section_projection ambientHomotopy

private def kernelPoint : actualKernel.X 0 := (retract.f 0).hom (ULift.up (1 : R) : U)

private lemma kernelPoint_value :
    ((kernel.ι projection).f 0).hom kernelPoint = (ULift.up (1 : R) : U) := by
  have h : retract ≫ kernel.ι projection = 𝟙 disk := by
    rw [splitHomotopyKernelRetraction_ι]
    simp only [projection, sectionMap, zero_comp, sub_zero]
  have h0 := HomologicalComplex.congr_hom h 0
  change retract.f 0 ≫ (kernel.ι projection).f 0 = 𝟙 (disk.X 0) at h0
  exact ConcreteCategory.congr_hom h0 (ULift.up (1 : R) : U)

private lemma kernelPoint_ne_zero : kernelPoint ≠ 0 := by
  intro h
  have hv := kernelPoint_value
  rw [h, map_zero] at hv
  exact (by decide : (1 : R) ≠ 0) (congrArg ULift.down hv.symm)

private lemma contraction_boundary :
    (actualKernel.d 1 0).hom ((actualContraction.hom 0 1).hom kernelPoint) = kernelPoint := by
  have h := actualContraction.comm 0
  change 𝟙 (actualKernel.X 0) =
    actualKernel.d 0 (shape.next 0) ≫ actualContraction.hom (shape.next 0) 0 +
      actualContraction.hom 0 (shape.prev 0) ≫ actualKernel.d (shape.prev 0) 0 + 0 at h
  rw [show shape.next 0 = 0 by simp, show shape.prev 0 = 1 by simp,
    actualKernel.shape 0 0 (by decide), zero_comp, zero_add, add_zero] at h
  exact (ConcreteCategory.congr_hom h kernelPoint).symm

example : ((kernel.ι projection).f 0).hom kernelPoint = (ULift.up (1 : R) : U) :=
  kernelPoint_value

example : kernelPoint ≠ 0 := kernelPoint_ne_zero

example : (actualKernel.d 1 0).hom ((actualContraction.hom 0 1).hom kernelPoint) =
    kernelPoint ∧ kernelPoint ≠ 0 := ⟨contraction_boundary, kernelPoint_ne_zero⟩

example : Nonempty (Homotopy (𝟙 actualKernel) 0) :=
  splitHomotopyKernel_contractible projection sectionMap section_projection ambientHomotopy

example : actualKernel.Acyclic :=
  splitHomotopyKernel_acyclic projection sectionMap section_projection ambientHomotopy

example (n : ℕ) : IsZero (actualKernel.homology n) := by
  have hn : actualKernel.ExactAt n :=
    splitHomotopyKernel_acyclic projection sectionMap section_projection ambientHomotopy n
  exact hn.isZero_homology

end KernelDisk

namespace AlternatingTotal

private abbrev X : SimplicialObject C := (Functor.const SimplexCategoryᵒᵖ).obj coefficient
private abbrev A := (AlgebraicTopology.alternatingFaceMapComplex C).obj X
private abbrev B₀ := HomologicalComplex₂.singleMapBicomplexFunctorDownNat.obj A
private abbrev B := (AlgebraicTopology.alternatingSingleBicomplexFunctor C).obj X
private abbrev T := HomologicalComplex₂.totalFunctor C shape shape shape

private def a : B₀ ≅ B :=
  (AlgebraicTopology.alternatingFaceMapComplexCompMapHomologicalComplexIso
    (ChainComplex.single₀ C)).app X

private abbrev e := AlgebraicTopology.alternatingSingleTotalIso C X
private abbrev singleCoordinate := HomologicalComplex.singleObjXSelf shape 0 (A.X 1)

private def rowPoint (r : R) : (T.obj B₀).X 1 :=
  (B₀.ιTotal shape 1 0 1 rfl).hom (singleCoordinate.inv.hom (ULift.up r : U))

private def totalPoint (r : R) : (T.obj B).X 1 :=
  ((T.map a.hom).f 1).hom (rowPoint r)

private lemma a_cancel : T.map a.hom ≫ e.hom =
    (HomologicalComplex₂.single₀MapTotalIso A).hom := by
  change T.map a.hom ≫ (T.map a.inv ≫ (HomologicalComplex₂.single₀MapTotalIso A).hom) = _
  rw [← Category.assoc, ← T.map_comp, a.hom_inv_id, T.map_id, Category.id_comp]

private lemma totalPoint_value (r : R) :
    (e.hom.f 1).hom (totalPoint r) = (ULift.up r : U) := by
  have h := HomologicalComplex.congr_hom a_cancel 1
  have hv := ConcreteCategory.congr_hom h (rowPoint r)
  change (e.hom.f 1).hom (totalPoint r) =
    ((HomologicalComplex₂.single₀MapTotalIso A).hom.f 1).hom (rowPoint r) at hv
  have hi := ConcreteCategory.congr_hom
    (HomologicalComplex₂.ιTotal_comp_singleMapTotalIsoDownNat_hom_single A 1)
    (singleCoordinate.inv.hom (ULift.up r : U))
  change ((HomologicalComplex₂.single₀MapTotalIso A).hom.f 1).hom (rowPoint r) =
    singleCoordinate.hom.hom (singleCoordinate.inv.hom (ULift.up r : U)) at hi
  exact hv.trans (hi.trans (ModuleCat.hom_inv_apply singleCoordinate (ULift.up r : U)))

private def coefficientDouble : coefficient ⟶ coefficient :=
  ModuleCat.ofHom (X := coefficient) (Y := coefficient)
    ((2 : R) • (LinearMap.id : U →ₗ[R] U))

private def f : X ⟶ X := (Functor.const SimplexCategoryᵒᵖ).map coefficientDouble
private abbrev totalMap := (AlgebraicTopology.alternatingSingleTotalFunctor C).map f

private lemma faceMap_value (r : R) :
    (((AlgebraicTopology.alternatingFaceMapComplex C).map f).f 1).hom (ULift.up r : U) =
      (ULift.up (2 * r) : U) := by
  change coefficientDouble.hom (ULift.up r : U) = (ULift.up (2 * r) : U)
  rfl

private lemma mapped_total_value :
    (e.hom.f 1).hom ((totalMap.f 1).hom (totalPoint 1)) = (ULift.up (2 : R) : U) := by
  have h := HomologicalComplex.congr_hom
    (AlgebraicTopology.alternatingSingleTotalIso_naturality C f) 1
  have hv := ConcreteCategory.congr_hom h (totalPoint 1)
  change (e.hom.f 1).hom ((totalMap.f 1).hom (totalPoint 1)) =
    (((AlgebraicTopology.alternatingFaceMapComplex C).map f).f 1).hom
      ((e.hom.f 1).hom (totalPoint 1)) at hv
  rw [totalPoint_value, faceMap_value, mul_one] at hv
  exact hv

example : (e.hom.f 1).hom (totalPoint 1) = (ULift.up (1 : R) : U) := totalPoint_value 1

example : totalPoint 1 ≠ 0 := by
  intro h
  have hv := totalPoint_value 1
  rw [h, map_zero] at hv
  exact (by decide : (1 : R) ≠ 0) (congrArg ULift.down hv.symm)

example : (e.hom.f 1).hom ((totalMap.f 1).hom (totalPoint 1)) =
    (ULift.up (2 : R) : U) := mapped_total_value

example : (totalMap.f 1).hom (totalPoint 1) ≠ totalPoint 1 := by
  intro h
  have hv := congrArg (e.hom.f 1).hom h
  rw [mapped_total_value, totalPoint_value] at hv
  exact (by decide : (2 : R) ≠ 1) (congrArg ULift.down hv)

example : totalMap ≫ e.hom = e.hom ≫ (AlgebraicTopology.alternatingFaceMapComplex C).map f :=
  AlgebraicTopology.alternatingSingleTotalIso_naturality C f

example : (((AlgebraicTopology.alternatingSingleTotalNatIso C).hom.app X).f 1).hom
    (totalPoint 1) = (ULift.up (1 : R) : U) := totalPoint_value 1

end AlternatingTotal

end PositivePairingQuotientComparisonTests
