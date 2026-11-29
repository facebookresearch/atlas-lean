/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua

module

public import MathlibExt.CategoryTheory.Monoidal.Comon.ReconstructionTransport
public import MathlibExt.CategoryTheory.Monoidal.Comon.ReducedPrimitiveTransport
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
public import Mathlib.Data.ZMod.Basic
public meta import Mathlib.Tactic.NormNum

/-!
# Split reduction and primitive kernels under scalar extension

The raw noncounital module is ℤ with coproduct δ(1)=2(1⊗1).
Extension to ZMod6 transports its reconstructed coaugmentation and split reduction.
The original coproduct kernel is zero, while the target has the independently formed
primitive3. Thus split-counit comparison remains invertible even when the selected
primitive-kernel comparison is not.

A separate zero-coproduct fixture earns preservation of the selected zero kernel and
uses the native primitive comparison isomorphism. Its actual coefficient2 and3 maps
provide nonzero and annihilation controls. No desired comparison result is an input.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory
open scoped TensorProduct ComonObj

namespace MathlibExtTest.ReducedTransportScalar

private abbrev C := ModuleCat.{0} ℤ
private abbrev R := ZMod 6
private abbrev D := ModuleCat.{0} R
private abbrev scalar : ℤ →+* R := Int.castRingHom R
local instance scalarAlgebra : Algebra ℤ R := scalar.toAlgebra
private abbrev F : C ⥤ D := ModuleCat.extendScalars scalar
private abbrev Z : C := ModuleCat.of ℤ ℤ
private abbrev eZ := TensorProduct.rid ℤ ℤ

private def delta (n : ℤ) : Z ⟶ Z ⊗ Z := ModuleCat.ofHom (n • eZ.symm.toLinearMap)
private lemma delta_apply (n x : ℤ) : (delta n).hom x = n • (x ⊗ₜ[ℤ] (1 : ℤ)) := rfl

private def raw (n : ℤ) : ComonObj.Noncounital C :=
  ⟨{ V := Z, str := delta n }, by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change TensorProduct.map (LinearMap.id : ℤ →ₗ[ℤ] ℤ) (delta n).hom ((delta n).hom x) =
      (TensorProduct.assoc ℤ ℤ ℤ ℤ)
        (TensorProduct.map (delta n).hom (LinearMap.id : ℤ →ₗ[ℤ] ℤ) ((delta n).hom x))
    simp only [delta_apply, map_smul, TensorProduct.map_tmul, LinearMap.id_apply,
      TensorProduct.tmul_smul, TensorProduct.smul_tmul', TensorProduct.assoc_tmul,
      smul_smul]⟩

private abbrev B := raw 2
private abbrev A := ComonObj.Reconstruction.carrier B
private instance : ComonObj A := ComonObj.Reconstruction.comonObj B
attribute [local instance] ComonObj.instTensorUnit
private abbrev η := ComonObj.Reconstruction.coaug B
private instance : IsComonHom η := ComonObj.Reconstruction.coaugIsComonHom B
private abbrev inclusion := ComonObj.Reconstruction.inclusion B
private abbrev projection := ComonObj.Reconstruction.projection B
private abbrev imageB := ComonObj.Noncounital.transportObj F B
private abbrev imageA := F.obj A
private instance : ComonObj imageA := Functor.obj.instComonObj A F
private abbrev imageη := ComonObj.primitivePoint F η
private instance : IsComonHom imageη := by infer_instance
private abbrev targetA := ComonObj.Reconstruction.carrier imageB
private instance : ComonObj targetA := ComonObj.Reconstruction.comonObj imageB
private abbrev targetη := ComonObj.Reconstruction.coaug imageB
private instance : IsComonHom targetη := ComonObj.Reconstruction.coaugIsComonHom imageB

private def ringCoordinate : F.obj Z ≃ₗ[R] R := AlgebraTensorModule.rid ℤ R R
private def generator : F.obj Z := (1 : R) ⊗ₜ[ℤ] (1 : ℤ)
private def targetThree : F.obj Z := (3 : R) ⊗ₜ[ℤ] (1 : ℤ)

private lemma generator_value : ringCoordinate generator = (1 : R) := by
  simpa only [ringCoordinate, generator, AlgebraTensorModule.rid_tmul, one_smul]
private lemma three_value : ringCoordinate targetThree = (3 : R) := by
  simpa only [ringCoordinate, targetThree, AlgebraTensorModule.rid_tmul, one_smul]

private lemma delta_injective : Mono (delta 2) := by
  apply (ModuleCat.mono_iff_injective (delta 2)).2
  intro x y h
  have hv := congrArg eZ h
  simp only [delta_apply, map_smul, TensorProduct.rid_tmul, one_smul, smul_eq_mul] at hv
  exact mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0) hv

private lemma source_delta_kernel_zero : IsZero (kernel (delta 2)) := by
  let _ : Mono (delta 2) := delta_injective
  exact isZero_kernel_of_mono _

private lemma image_delta_value (r : R) :
    (ComonObj.Noncounital.comul imageB).hom (r ⊗ₜ[ℤ] (1 : ℤ)) =
      (2 * r) • (generator ⊗ₜ[R] generator) := by
  change (Functor.OplaxMonoidal.δ F Z Z).hom
    ((F.map (delta 2)).hom (r ⊗ₜ[ℤ] (1 : ℤ))) = _
  change (AlgebraTensorModule.distribBaseChange ℤ R ℤ ℤ)
    (r ⊗ₜ[ℤ] ((delta 2).hom (1 : ℤ))) = _
  rw [delta_apply, ← TensorProduct.smul_tmul]
  change (AlgebraTensorModule.distribBaseChange ℤ R ℤ ℤ)
    ((r * 2) ⊗ₜ[ℤ] ((1 : ℤ) ⊗ₜ[ℤ] (1 : ℤ))) = _
  rw [AlgebraTensorModule.distribBaseChange_tmul]
  have h : (r * 2) ⊗ₜ[ℤ] (1 : ℤ) = (r * 2) • generator := by
    change (r * 2) ⊗ₜ[ℤ] (1 : ℤ) = ((r * 2) * 1) ⊗ₜ[ℤ] (1 : ℤ)
    rw [mul_one]
  rw [h, ← TensorProduct.smul_tmul', mul_comm r 2]

private lemma target_three_delta_zero :
    (ComonObj.Noncounital.comul imageB).hom targetThree = 0 := by
  change (ComonObj.Noncounital.comul imageB).hom ((3 : R) ⊗ₜ[ℤ] (1 : ℤ)) = 0
  rw [image_delta_value]
  have h : (2 : R) * 3 = 0 := by norm_num
  rw [h, zero_smul]

private abbrev transport := ComonObj.Reconstruction.carrierTransportIso F B
private instance : IsComonHom transport.hom where
  hom_counit := ComonObj.Reconstruction.carrierTransportIso_counit F B
  hom_comul := ComonObj.Reconstruction.carrierTransportIso_comul F B

private lemma transport_point : imageη ≫ transport.hom = targetη :=
  ComonObj.Reconstruction.coaug_transport F B

private lemma target_inclusion_equation :
    ComonObj.Reconstruction.inclusion imageB ≫
        ComonObj.primitiveEquation targetA targetη =
      ComonObj.Noncounital.comul imageB ≫
        (ComonObj.Reconstruction.inclusion imageB ⊗ₘ
          ComonObj.Reconstruction.inclusion imageB) := by
  let e := ComonObj.Reconstruction.reducedCarrierIso imageB
  let i := ComonObj.Reduction.inclusion targetA
  calc
    _ = (e.inv ≫ i) ≫ ComonObj.primitiveEquation targetA targetη := by
      rw [ComonObj.Reconstruction.reducedCarrierIso_inv_inclusion]
    _ = e.inv ≫ (ComonObj.Reduction.comul targetA targetη ≫ (i ⊗ₘ i)) := by
      rw [Category.assoc, ComonObj.Reduction.inclusion_primitive]
    _ = (e.inv ≫ ComonObj.Reduction.comul targetA targetη) ≫ (i ⊗ₘ i) :=
      (Category.assoc _ _ _).symm
    _ = (ComonObj.Noncounital.comul imageB ≫ (e.inv ⊗ₘ e.inv)) ≫ (i ⊗ₘ i) := by
      rw [ComonObj.Reconstruction.reducedCarrierIso_inv_comul]
    _ = _ := by
      simp only [Category.assoc, tensorHom_comp_tensorHom,
        ComonObj.Reconstruction.reducedCarrierIso_inv_inclusion]

private def threeSpan : (𝟙_ D) ⟶ F.obj Z :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton R (F.obj Z) targetThree)

private lemma threeSpan_comul : threeSpan ≫ ComonObj.Noncounital.comul imageB = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro r
  change (ComonObj.Noncounital.comul imageB).hom (r • targetThree) = 0
  rw [map_smul, target_three_delta_zero, smul_zero]

/-- This source map is formed from the raw scalar tensor and image inclusion. -/
private abbrev rawImageThree := threeSpan ≫ F.map inclusion

private lemma rawImageThree_primitive :
    rawImageThree ≫ ComonObj.primitiveEquation imageA imageη = 0 := by
  apply (cancel_mono (transport.hom ⊗ₘ transport.hom)).mp
  rw [Category.assoc,
    ComonObj.primitiveEquation_naturality imageη targetη transport.hom transport_point]
  change (threeSpan ≫ F.map inclusion) ≫ transport.hom ≫
      ComonObj.primitiveEquation targetA targetη = _
  rw [Category.assoc, ComonObj.Reconstruction.image_inclusion_transport,
    Category.assoc, target_inclusion_equation, ← Category.assoc, threeSpan_comul]
  simp only [zero_comp]

private abbrev imageEquation := ComonObj.primitiveEquation imageA imageη
private abbrev imagePrimitive := ComonObj.primitives imageA imageη
private def primitiveThreeMap : (𝟙_ D) ⟶ imagePrimitive :=
  kernel.lift imageEquation rawImageThree rawImageThree_primitive
private def primitiveThree : imagePrimitive := primitiveThreeMap.hom (1 : R)
private abbrev primitiveCoordinate : imagePrimitive ⟶ F.obj Z :=
  kernel.ι imageEquation ≫ transport.hom ≫ ComonObj.Reconstruction.projection imageB

private lemma primitiveThreeMap_coordinate : primitiveThreeMap ≫ primitiveCoordinate =
    threeSpan := by
  rw [primitiveCoordinate, ← Category.assoc, kernel.lift_ι]
  change (threeSpan ≫ F.map inclusion) ≫ transport.hom ≫
      ComonObj.Reconstruction.projection imageB = _
  rw [Category.assoc, ComonObj.Reconstruction.image_inclusion_transport,
    ComonObj.Reconstruction.inclusion_projection, Category.comp_id]

private lemma primitiveThree_value : ringCoordinate (primitiveCoordinate.hom primitiveThree) =
    (3 : R) := by
  have h := ConcreteCategory.congr_hom primitiveThreeMap_coordinate (1 : R)
  change primitiveCoordinate.hom primitiveThree = threeSpan.hom (1 : R) at h
  rw [h]
  change ringCoordinate ((1 : R) • targetThree) = 3
  rw [one_smul, three_value]

private lemma source_reduced_comul_mono : Mono (ComonObj.Reduction.comul A η) := by
  let e := ComonObj.Reconstruction.reducedCarrierIso B
  have h : ComonObj.Reduction.comul A η =
      e.hom ≫ delta 2 ≫ (e.inv ⊗ₘ e.inv) := by
    apply (cancel_epi e.inv).mp
    rw [Iso.inv_hom_id_assoc]
    exact ComonObj.Reconstruction.reducedCarrierIso_inv_comul B
  let _ : Mono (delta 2) := delta_injective
  rw [h]
  infer_instance

private lemma source_primitives_zero : IsZero (ComonObj.primitives A η) := by
  let _ : Mono (ComonObj.Reduction.comul A η) := source_reduced_comul_mono
  exact (isZero_kernel_of_mono (ComonObj.Reduction.comul A η)).of_iso
    (ComonObj.Reduction.primitiveIso A η)

private lemma image_source_primitives_zero : IsZero (F.obj (ComonObj.primitives A η)) := by
  apply (IsZero.iff_id_eq_zero _).2
  rw [← F.map_id, source_primitives_zero.eq_zero_of_src, F.map_zero]

private lemma comparison_zero : ComonObj.primitiveComparison F A η = 0 :=
  image_source_primitives_zero.eq_zero_of_src _

private def reductionThree : F.obj (ComonObj.Reduction.reduced A) :=
  (F.map (ComonObj.Reconstruction.reducedCarrierIso B).inv).hom targetThree
private abbrev reductionCoordinate : ComonObj.Reduction.reduced imageA ⟶ F.obj Z :=
  ComonObj.Reduction.inclusion imageA ≫ transport.hom ≫
    ComonObj.Reconstruction.projection imageB

private lemma reduction_three_value :
    ringCoordinate (reductionCoordinate.hom
      ((ComonObj.Reduction.comparisonIso F A η).hom.hom reductionThree)) = 3 := by
  have h : F.map (ComonObj.Reconstruction.reducedCarrierIso B).inv ≫
      (ComonObj.Reduction.comparisonIso F A η).hom ≫ reductionCoordinate =
        𝟙 (F.obj Z) := by
    change F.map (ComonObj.Reconstruction.reducedCarrierIso B).inv ≫
      ComonObj.Reduction.comparison F A ≫ ComonObj.Reduction.inclusion imageA ≫
        transport.hom ≫ ComonObj.Reconstruction.projection imageB = _
    rw [ComonObj.Reduction.comparison_inclusion, ← F.map_comp_assoc,
      ComonObj.Reconstruction.reducedCarrierIso_inv_inclusion,
      ComonObj.Reconstruction.image_inclusion_transport_assoc,
      ComonObj.Reconstruction.inclusion_projection]
  have hv := ConcreteCategory.congr_hom h targetThree
  change reductionCoordinate.hom
    ((ComonObj.Reduction.comparisonIso F A η).hom.hom reductionThree) = targetThree at hv
  rw [hv, three_value]

/-- The independent scalar tensor survives the split-counit comparison. -/
example : IsIso (ComonObj.Reduction.comparison F A) ∧
    ringCoordinate (reductionCoordinate.hom
      ((ComonObj.Reduction.comparisonIso F A η).hom.hom reductionThree)) = 3 := by
  exact ⟨by change IsIso (ComonObj.Reduction.comparisonIso F A η).hom; infer_instance,
    reduction_three_value⟩

/-- The source primitive kernel is zero; the target primitive has coordinate3. -/
example : IsZero (kernel (delta 2)) ∧ IsZero (ComonObj.primitives A η) ∧
    ringCoordinate (primitiveCoordinate.hom primitiveThree) = 3 ∧ primitiveThree ≠ 0 := by
  refine ⟨source_delta_kernel_zero, source_primitives_zero, primitiveThree_value, ?_⟩
  intro h
  have hv := primitiveThree_value
  rw [h, map_zero, map_zero] at hv
  norm_num at hv

/-- Native primitive comparison cannot hit the independently lifted target point. -/
example : ¬ ∃ p : F.obj (ComonObj.primitives A η),
    (ComonObj.primitiveComparison F A η).hom p = primitiveThree := by
  rintro ⟨p, hp⟩
  have h : primitiveThree = 0 := by
    rw [comparison_zero] at hp
    exact hp.symm
  have hv := primitiveThree_value
  rw [h, map_zero, map_zero] at hv
  norm_num at hv

/-- Failure of primitive comparison is a genuine failure of selected-kernel preservation. -/
example : ¬ IsIso (ComonObj.primitiveComparison F A η) ∧
    ¬ PreservesLimit (parallelPair (ComonObj.primitiveEquation A η) 0) F := by
  have hni : ¬ IsIso (ComonObj.primitiveComparison F A η) := by
    intro h
    let _ : IsIso (ComonObj.primitiveComparison F A η) := h
    have ht := image_source_primitives_zero.of_iso
      (asIso (ComonObj.primitiveComparison F A η)).symm
    have hz : primitiveThree = 0 := by
      have hi := ConcreteCategory.congr_hom (ht.eq_zero_of_src (𝟙 imagePrimitive)) primitiveThree
      exact hi
    have hv := primitiveThree_value
    rw [hz, map_zero, map_zero] at hv
    norm_num at hv
  refine ⟨hni, ?_⟩
  intro hp
  let _ : PreservesLimit (parallelPair (ComonObj.primitiveEquation A η) 0) F := hp
  exact hni (ComonObj.primitiveComparison_isIso F A η)

/-- Reconstruction preserves the actual unit and raw second-summand coordinates. -/
example : (transport.hom ≫ ComonObj.Reconstruction.counit imageB).hom
      (imageη.hom (1 : R)) = 1 ∧
    ringCoordinate ((transport.hom ≫ ComonObj.Reconstruction.projection imageB).hom
      ((F.map inclusion).hom generator)) = 1 := by
  constructor
  · have h := ConcreteCategory.congr_hom
      (ComonObj.Reconstruction.coaug_transport F B) (1 : R)
    change transport.hom.hom (imageη.hom 1) = targetη.hom 1 at h
    change (ComonObj.Reconstruction.counit imageB).hom
      (transport.hom.hom (imageη.hom 1)) = 1
    rw [h]
    exact ConcreteCategory.congr_hom (ComonObj.Reconstruction.coaug_counit imageB) (1 : R)
  · have h := ConcreteCategory.congr_hom
      (ComonObj.Reconstruction.image_inclusion_transport F B) generator
    change transport.hom.hom ((F.map inclusion).hom generator) =
      (ComonObj.Reconstruction.inclusion imageB).hom generator at h
    change ringCoordinate ((ComonObj.Reconstruction.projection imageB).hom
      (transport.hom.hom ((F.map inclusion).hom generator))) = 1
    rw [h]
    have hp := ConcreteCategory.congr_hom
      (ComonObj.Reconstruction.inclusion_projection imageB) generator
    change (ComonObj.Reconstruction.projection imageB).hom
      ((ComonObj.Reconstruction.inclusion imageB).hom generator) = generator at hp
    rw [hp, generator_value]

namespace ZeroCoproduct

private abbrev B₀ := raw 0
private abbrev A₀ := ComonObj.Reconstruction.carrier B₀
local instance : ComonObj A₀ := ComonObj.Reconstruction.comonObj B₀
private abbrev η₀ := ComonObj.Reconstruction.coaug B₀
local instance : IsComonHom η₀ := ComonObj.Reconstruction.coaugIsComonHom B₀
private abbrev ι₀ := ComonObj.Reconstruction.inclusion B₀
private abbrev imageA₀ := F.obj A₀
local instance : ComonObj imageA₀ := Functor.obj.instComonObj A₀ F
private abbrev imageη₀ := ComonObj.primitivePoint F η₀
local instance : IsComonHom imageη₀ := by infer_instance
private abbrev equation₀ := ComonObj.primitiveEquation A₀ η₀
private abbrev imageEquation₀ := ComonObj.primitiveEquation imageA₀ imageη₀
private abbrev P₀ := ComonObj.primitives A₀ η₀
private abbrev imageP₀ := ComonObj.primitives imageA₀ imageη₀
private abbrev e₀ := ComonObj.Reconstruction.reducedCarrierIso B₀
private abbrev transport₀ := ComonObj.Reconstruction.carrierTransportIso F B₀
private abbrev imageB₀ := ComonObj.Noncounital.transportObj F B₀

private lemma delta_zero : delta 0 = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (0 : ℤ) • (x ⊗ₜ[ℤ] (1 : ℤ)) = 0
  exact zero_smul _ _

private lemma reduced_comul_zero : ComonObj.Reduction.comul A₀ η₀ = 0 := by
  apply (cancel_epi e₀.inv).mp
  rw [ComonObj.Reconstruction.reducedCarrierIso_inv_comul]
  change delta 0 ≫ (e₀.inv ⊗ₘ e₀.inv) = e₀.inv ≫ 0
  rw [delta_zero, zero_comp, comp_zero]

local instance reducedKernelPreserved :
    PreservesLimit (parallelPair (ComonObj.Reduction.comul A₀ η₀) 0) F :=
  preservesKernel_zero' F _ reduced_comul_zero

local instance primitiveKernelPreserved : PreservesLimit (parallelPair equation₀ 0) F :=
  ComonObj.Reduction.preservesPrimitiveKernel_of_preservesReduced F A₀ η₀

private lemma inclusion_primitive_zero : ι₀ ≫ equation₀ = 0 := by
  rw [← ComonObj.Reconstruction.reducedCarrierIso_inv_inclusion B₀,
    Category.assoc, ComonObj.Reduction.inclusion_primitive, reduced_comul_zero,
    comp_zero, comp_zero]

private def rawPrimitiveLift : Z ⟶ P₀ := kernel.lift equation₀ ι₀ inclusion_primitive_zero
private def sourcePoint : F.obj P₀ := (F.map rawPrimitiveLift).hom generator
private def imageRawLift : F.obj Z ⟶ imageP₀ :=
  kernel.lift imageEquation₀ (F.map ι₀) (by
    rw [← ComonObj.primitiveEquation_transport F A₀ η₀, ← Category.assoc,
      ← F.map_comp, inclusion_primitive_zero, F.map_zero, zero_comp])
private def imagePoint : imageP₀ := imageRawLift.hom generator
private abbrev imageCoordinate : imageP₀ ⟶ F.obj Z :=
  kernel.ι imageEquation₀ ≫ F.map (ComonObj.Reconstruction.projection B₀)

private lemma imageRawLift_coordinate : imageRawLift ≫ imageCoordinate = 𝟙 (F.obj Z) := by
  rw [imageCoordinate, ← Category.assoc, kernel.lift_ι, ← F.map_comp,
    ComonObj.Reconstruction.inclusion_projection, F.map_id]

private lemma comparison_rawLift :
    F.map rawPrimitiveLift ≫ ComonObj.primitiveComparison F A₀ η₀ = imageRawLift := by
  apply (cancel_mono (kernel.ι imageEquation₀)).mp
  rw [Category.assoc, ComonObj.primitiveComparison_ι, ← F.map_comp, kernel.lift_ι,
    kernel.lift_ι]

private lemma comparison_sourcePoint :
    (ComonObj.primitiveComparison F A₀ η₀).hom sourcePoint = imagePoint := by
  exact ConcreteCategory.congr_hom comparison_rawLift generator

private lemma imagePoint_value : ringCoordinate (imageCoordinate.hom imagePoint) = 1 := by
  have h := ConcreteCategory.congr_hom imageRawLift_coordinate generator
  change imageCoordinate.hom imagePoint = generator at h
  rw [h, generator_value]

private def coefficient (n : ℤ) : Z ⟶ Z :=
  ModuleCat.ofHom (n • (LinearMap.id : ℤ →ₗ[ℤ] ℤ))

private def coefficientNoncounital (n : ℤ) : B₀ ⟶ B₀ :=
  ObjectProperty.homMk
    { f := coefficient n
      h := by
        change delta 0 ≫ (coefficient n ⊗ₘ coefficient n) = coefficient n ≫ delta 0
        rw [delta_zero, zero_comp, comp_zero] }

private abbrev reconstructedMap (n : ℤ) :=
  ComonObj.Reconstruction.map (coefficientNoncounital n)
local instance (n : ℤ) : IsComonHom (reconstructedMap n) := by infer_instance
private abbrev primitiveMap (n : ℤ) :=
  ComonObj.primitivesMap η₀ η₀ (reconstructedMap n)
    (ComonObj.Reconstruction.coaug_map (coefficientNoncounital n))
local instance (n : ℤ) : IsComonHom (F.map (reconstructedMap n)) := by infer_instance
private abbrev imagePrimitiveMap (n : ℤ) :=
  ComonObj.primitivesMap imageη₀ imageη₀ (F.map (reconstructedMap n))
    (ComonObj.primitivePoint_naturality F η₀ η₀ (reconstructedMap n)
      (ComonObj.Reconstruction.coaug_map (coefficientNoncounital n)))

private lemma rawLift_coefficient (n : ℤ) :
    rawPrimitiveLift ≫ primitiveMap n = coefficient n ≫ rawPrimitiveLift := by
  apply (cancel_mono (kernel.ι equation₀)).mp
  rw [Category.assoc, ComonObj.primitivesMap_ι, ← Category.assoc, kernel.lift_ι,
    ComonObj.Reconstruction.inclusion_map, Category.assoc, kernel.lift_ι]
  rfl

private lemma imageRawLift_coefficient (n : ℤ) :
    imageRawLift ≫ imagePrimitiveMap n = F.map (coefficient n) ≫ imageRawLift := by
  apply (cancel_mono (kernel.ι imageEquation₀)).mp
  rw [Category.assoc, ComonObj.primitivesMap_ι, ← Category.assoc, kernel.lift_ι,
    ← F.map_comp, ComonObj.Reconstruction.inclusion_map, F.map_comp,
    Category.assoc, kernel.lift_ι]
  rfl

private lemma coefficient_map (n : ℤ) :
    F.map (coefficient n) = n • (𝟙 (F.obj Z)) := by
  change F.map (n • (𝟙 Z)) = _
  rw [Functor.map_zsmul, F.map_id]

private lemma coefficient_coordinate (n : ℤ) (z : F.obj Z) :
    ringCoordinate ((F.map (coefficient n)).hom z) = (n : R) * ringCoordinate z := by
  have h := ConcreteCategory.congr_hom (coefficient_map n) z
  change (F.map (coefficient n)).hom z = n • z at h
  rw [h, map_zsmul, zsmul_eq_mul]

private lemma coefficient_value (n : ℤ) (r : R) :
    ringCoordinate ((F.map (coefficient n)).hom (r ⊗ₜ[ℤ] (1 : ℤ))) = (n : R) * r := by
  rw [coefficient_coordinate]
  simp only [ringCoordinate, AlgebraTensorModule.rid_tmul, one_smul]

private lemma image_map_value (n : ℤ) :
    ringCoordinate (imageCoordinate.hom ((imagePrimitiveMap n).hom imagePoint)) = (n : R) := by
  have h : imageRawLift ≫ imagePrimitiveMap n ≫ imageCoordinate = F.map (coefficient n) := by
    rw [← Category.assoc, imageRawLift_coefficient, Category.assoc,
      imageRawLift_coordinate, Category.comp_id]
  have hv := ConcreteCategory.congr_hom h generator
  change imageCoordinate.hom ((imagePrimitiveMap n).hom imagePoint) =
    (F.map (coefficient n)).hom generator at hv
  rw [hv]
  exact (coefficient_value n 1).trans (mul_one _)

private lemma raw_complement :
    ComonObj.Reconstruction.projection B₀ ≫ ι₀ =
      𝟙 A₀ - ComonObj.Reconstruction.counit B₀ ≫ η₀ := by
  change (biprod.snd : A₀ ⟶ Z) ≫ biprod.inr = 𝟙 A₀ - biprod.fst ≫ biprod.inl
  apply biprod.hom_ext'
  · simp only [Preadditive.comp_sub, Category.comp_id, Category.assoc,
      biprod.inl_snd_assoc, biprod.inl_fst_assoc, Category.id_comp, zero_comp, sub_self]
  · simp only [Preadditive.comp_sub, Category.comp_id, Category.assoc,
      biprod.inr_snd_assoc, biprod.inr_fst_assoc, Category.id_comp, zero_comp, sub_zero]

private def rawPrimitiveIso : Z ≅ P₀ where
  hom := rawPrimitiveLift
  inv := kernel.ι equation₀ ≫ ComonObj.Reconstruction.projection B₀
  hom_inv_id := by
    rw [← Category.assoc, kernel.lift_ι, ComonObj.Reconstruction.inclusion_projection]
  inv_hom_id := by
    apply (cancel_mono (kernel.ι equation₀)).mp
    simp only [Category.assoc, kernel.lift_ι, raw_complement,
      Preadditive.comp_sub, Category.comp_id,
      ComonObj.Reduction.primitiveKernel_counit_assoc, zero_comp, sub_zero,
      Category.id_comp]

private lemma coordinate_injective : Function.Injective imageCoordinate.hom := by
  let _ : IsIso rawPrimitiveLift := by
    change IsIso rawPrimitiveIso.hom
    infer_instance
  have he : IsIso imageRawLift := by
    rw [← comparison_rawLift]
    have hc : IsIso (ComonObj.primitiveComparison F A₀ η₀) :=
      ComonObj.primitiveComparison_isIso F A₀ η₀
    let _ := hc
    infer_instance
  let _ := he
  have hinv : imageCoordinate = (asIso imageRawLift).inv := by
    apply (cancel_epi imageRawLift).mp
    rw [imageRawLift_coordinate, Iso.hom_inv_id]
  rw [hinv]
  exact (ModuleCat.mono_iff_injective _).mp inferInstance

/-- Zero reduced coproduct earns both selected preservation descriptions and the native Iso. -/
example : PreservesLimit (parallelPair equation₀ 0) F ∧
    (ComonObj.Reduction.primitiveIsoViaReduced F A₀ η₀).hom =
      (ComonObj.primitiveIso F A₀ η₀).hom ∧
    ringCoordinate (imageCoordinate.hom ((ComonObj.primitiveIso F A₀ η₀).hom.hom
      sourcePoint)) = 1 := by
  refine ⟨inferInstance, ?_, ?_⟩
  · rw [ComonObj.Reduction.primitiveIsoViaReduced_eq]
  · rw [ComonObj.primitiveIso_hom, comparison_sourcePoint, imagePoint_value]

/-- The raw unit coefficient becomes a nonzero2 under the actual primitive coefficient map. -/
example : ringCoordinate (imageCoordinate.hom ((imagePrimitiveMap 2).hom imagePoint)) = 2 ∧
    (imagePrimitiveMap 2).hom imagePoint ≠ 0 := by
  refine ⟨image_map_value 2, ?_⟩
  intro h
  have hv := image_map_value 2
  rw [h, map_zero, map_zero] at hv
  norm_num at hv

/-- Multiplication by3 annihilates that2, as an equality of primitive elements. -/
example : (imagePrimitiveMap 3).hom ((imagePrimitiveMap 2).hom imagePoint) = 0 := by
  apply coordinate_injective
  apply ringCoordinate.injective
  rw [map_zero, map_zero]
  have h := ConcreteCategory.congr_hom (imageRawLift_coefficient 2) generator
  change (imagePrimitiveMap 2).hom imagePoint =
    imageRawLift.hom ((F.map (coefficient 2)).hom generator) at h
  rw [h]
  have h₃ := ConcreteCategory.congr_hom
    (imageRawLift_coefficient 3) ((F.map (coefficient 2)).hom generator)
  rw [h₃]
  have hp := ConcreteCategory.congr_hom imageRawLift_coordinate
    ((F.map (coefficient 3)).hom ((F.map (coefficient 2)).hom generator))
  rw [hp, coefficient_coordinate, coefficient_coordinate, generator_value]
  norm_num

/-- Coefficient transport fixes the actual coaugmentation and preserves the comparison square. -/
example : imageη₀ ≫ F.map (reconstructedMap 2) = imageη₀ ∧
    F.map (primitiveMap 2) ≫ (ComonObj.primitiveIso F A₀ η₀).hom =
      (ComonObj.primitiveIso F A₀ η₀).hom ≫ imagePrimitiveMap 2 := by
  constructor
  · exact ComonObj.primitivePoint_naturality F η₀ η₀ (reconstructedMap 2)
      (ComonObj.Reconstruction.coaug_map (coefficientNoncounital 2))
  · rw [ComonObj.primitiveIso_hom]
    exact ComonObj.primitiveComparison_naturality F η₀ η₀ (reconstructedMap 2)
      (ComonObj.Reconstruction.coaug_map (coefficientNoncounital 2))

/-- Both raw reconstruction routes have scalar coordinate2, with a retained unit coordinate1. -/
example : ringCoordinate
      ((ComonObj.Reconstruction.projection imageB₀).hom
        (transport₀.hom.hom ((F.map (reconstructedMap 2)).hom ((F.map ι₀).hom generator)))) = 2 ∧
    imageη₀ ≫ F.map (reconstructedMap 3) = imageη₀ ∧
    F.map (reconstructedMap 2) ≫ transport₀.hom = transport₀.hom ≫
      ComonObj.Reconstruction.map (ComonObj.Noncounital.transportMap F
        (coefficientNoncounital 2)) := by
  refine ⟨?_, ?_, ?_⟩
  · have h : F.map ι₀ ≫ F.map (reconstructedMap 2) ≫ transport₀.hom ≫
        ComonObj.Reconstruction.projection imageB₀ = F.map (coefficient 2) := by
      rw [← F.map_comp_assoc, ComonObj.Reconstruction.inclusion_map,
        F.map_comp, Category.assoc,
        ComonObj.Reconstruction.image_inclusion_transport_assoc,
        ComonObj.Reconstruction.inclusion_projection, Category.comp_id]
      rfl
    have hv := ConcreteCategory.congr_hom h generator
    rw [hv]
    exact (coefficient_value 2 1).trans (mul_one _)
  · exact ComonObj.primitivePoint_naturality F η₀ η₀ (reconstructedMap 3)
      (ComonObj.Reconstruction.coaug_map (coefficientNoncounital 3))
  · exact ComonObj.Reconstruction.carrierTransportIso_naturality F
      (coefficientNoncounital 2)

end ZeroCoproduct

end MathlibExtTest.ReducedTransportScalar
