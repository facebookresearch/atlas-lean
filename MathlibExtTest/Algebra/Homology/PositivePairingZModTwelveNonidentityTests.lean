/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ChainGradedPairingPositiveQuotient
public import MathlibExt.Algebra.Category.ModuleCat.Monoidal.Universe
public import Mathlib.Algebra.Homology.Single
public import Mathlib.Data.ZMod.Basic
public meta import Lean.Elab.Tactic.Omega

/-!
# A nonidentity endomorphism of the positive pairing quotient

The degree-(1,1) pairing over `ZMod 12` is `4xy`, with coefficients in `Type 1`.
Scalar seven on the first factor and the target induces an endomorphism of
its component-image quotient. The classes `[7]` and `[1]` differ: multiplication
by three kills the relation module `4R` and detects nine and three respectively.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open HomologicalComplex.ChainGradedPairing
open scoped TensorProduct MonoidalCategory ModuleCat.UniverseTensor

namespace PositivePairingZModTwelveNonidentityTests

private abbrev R := ZMod 12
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


private lemma positiveImages_four :
    positiveImages (pairing 4) 2 =
      LinearMap.range (pairAt (pairing 4) 1 1 2 rfl).hom := by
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
    exact pairAt_mem_positiveImages (pairing 4) 1 1 2 rfl
      (by decide) (by decide) x

private lemma relations_four :
    positiveImages (pairing 4) 2 = LinearMap.range (scale 4) := by
  rw [positiveImages_four, pairing_pairAt_scale]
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
private abbrev imageQuotient :=
  positiveImageQuotient (pairing 4) inputBoundaryZero inputBoundaryZero

private def imageClass (r : R) : imageQuotient.X 2 :=
  ((positiveImageProjection (pairing 4) inputBoundaryZero inputBoundaryZero).f 2).hom
    (targetValue r)

private lemma relation_le_kernel_three :
    positiveImages (pairing 4) 2 ≤ LinearMap.ker (scale 3) := by
  rw [relations_four]
  rintro z ⟨y, rfl⟩
  change (3 : R) • ((4 : R) • y) = 0
  rw [smul_smul]
  have h : (3 : R) * 4 = 0 := by decide
  rw [h, zero_smul]

private def detector : imageQuotient.X 2 →ₗ[R] target.X 2 :=
  (positiveImages (pairing 4) 2).liftQ (scale 3) relation_le_kernel_three

private lemma detector_imageClass (r : R) :
    detector (imageClass r) = targetValue (3 * r) := by
  have h := DFunLike.congr_fun
    (Submodule.liftQ_mkQ (positiveImages (pairing 4) 2)
      (scale 3) relation_le_kernel_three) (targetValue r)
  exact h.trans (scale_value 3 r)

private def sourceSeven : source ⟶ source :=
  (HomologicalComplex.single C shape 1).map
    (ModuleCat.ofHom ((7 : R) • (LinearMap.id : U →ₗ[R] U)))

private def targetSeven : target ⟶ target :=
  (HomologicalComplex.single C shape 2).map
    (ModuleCat.ofHom ((7 : R) • (LinearMap.id : U →ₗ[R] U)))

private lemma sourceSeven_value (r : R) :
    (sourceSeven.f 1).hom (sourceValue r) = sourceValue (7 * r) := by
  rw [sourceSeven, HomologicalComplex.single_map_f_self]
  change sourceCoordinate.inv.hom
    ((7 : R) • sourceCoordinate.hom.hom (sourceValue r)) = _
  rw [sourceCoordinate_value]
  rfl

private lemma targetSeven_value (r : R) :
    (targetSeven.f 2).hom (targetValue r) = targetValue (7 * r) := by
  rw [targetSeven, HomologicalComplex.single_map_f_self]
  change targetCoordinate.inv.hom
    ((7 : R) • targetCoordinate.hom.hom (targetValue r)) = _
  rw [targetCoordinate_value]
  rfl

private lemma pairing_seven :
    tensorHom sourceSeven (𝟙 source) ≫ pairing 4 = pairing 4 ≫ targetSeven := by
  apply HomologicalComplex.to_single_hom_ext
  apply HomologicalComplex.mapBifunctor.hom_ext
    (K₁ := source) (K₂ := source) (F := MonoidalCategory.curriedTensor C) (c := shape)
  intro p q h
  change ιTensorObj source source p q 2 h ≫
      ((tensorHom sourceSeven (𝟙 source)).f 2 ≫ (pairing 4).f 2) =
    ιTensorObj source source p q 2 h ≫
      ((pairing 4).f 2 ≫ targetSeven.f 2)
  have hι : ιTensorObj source source p q 2 h ≫
      (tensorHom sourceSeven (𝟙 source)).f 2 =
      (sourceSeven.f p ⊗ₘ 𝟙 (source.X q)) ≫
        ιTensorObj source source p q 2 h := by
    simpa only [HomologicalComplex.tensorHom, HomologicalComplex.ιTensorObj,
      HomologicalComplex.id_f, CategoryTheory.MonoidalCategory.tensorHom_def_assoc] using!
      HomologicalComplex.ι_mapBifunctorMap sourceSeven (𝟙 source)
        (CategoryTheory.MonoidalCategory.curriedTensor C) shape p q 2 h
  rw [← Category.assoc, hι, Category.assoc]
  change (sourceSeven.f p ⊗ₘ 𝟙 (source.X q)) ≫
      pairAt (pairing 4) p q 2 h =
    pairAt (pairing 4) p q 2 h ≫ targetSeven.f 2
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
      change (pairAt (pairing 4) 1 1 2 rfl).hom
          (TensorProduct.map (sourceSeven.f 1).hom LinearMap.id
            (sourceValue r ⊗ₜ[R] sourceValue s)) =
        (targetSeven.f 2).hom
          ((pairAt (pairing 4) 1 1 2 rfl).hom (sourceValue r ⊗ₜ[R] sourceValue s))
      rw [TensorProduct.map_tmul, sourceSeven_value, LinearMap.id_apply,
        pairing_pairAt_value, pairing_pairAt_value, targetSeven_value]
      congr 1
      simp only [mul_assoc]
      exact mul_left_comm (4 : R) 7 (r * s)
    · simp [pairing_pairAt, component, hq]
  · simp [pairing_pairAt, component, hp]

private def imageMapSeven : imageQuotient ⟶ imageQuotient :=
  positiveImageQuotientMap (pairing 4) inputBoundaryZero inputBoundaryZero
    (pairing 4) inputBoundaryZero inputBoundaryZero sourceSeven (𝟙 source)
    targetSeven pairing_seven

private lemma imageMapSeven_value (r : R) :
    (imageMapSeven.f 2).hom (imageClass r) = imageClass (7 * r) := by
  have h := congrArg (fun f : target ⟶ imageQuotient => (f.f 2).hom (targetValue r))
    (positiveImageProjection_map (pairing 4) inputBoundaryZero inputBoundaryZero
      (pairing 4) inputBoundaryZero inputBoundaryZero sourceSeven (𝟙 source)
      targetSeven pairing_seven)
  change (imageMapSeven.f 2).hom (imageClass r) =
    ((positiveImageProjection (pairing 4) inputBoundaryZero inputBoundaryZero).f 2).hom
      ((targetSeven.f 2).hom (targetValue r)) at h
  rw [targetSeven_value] at h
  exact h

private lemma imageClass_seven_ne_one : imageClass 7 ≠ imageClass 1 := by
  intro h
  have hd := congrArg detector h
  rw [detector_imageClass, detector_imageClass] at hd
  exact (by decide : (3 : R) * 7 ≠ 3 * 1) (targetValue_injective hd)

/-- The native quotient map sends the unit class to a distinct class. -/
example : (imageMapSeven.f 2).hom (imageClass 1) = imageClass 7 ∧
    imageClass 7 ≠ imageClass 1 :=
  ⟨by simpa only [mul_one] using imageMapSeven_value 1, imageClass_seven_ne_one⟩

/-- The independent detector separates both quotient classes. -/
example : detector (imageClass 7) = targetValue 9 ∧
    detector (imageClass 1) = targetValue 3 := by
  constructor
  · rw [detector_imageClass, show (3 : R) * 7 = 9 by decide]
  · rw [detector_imageClass, mul_one]

/-- This is an endomorphism of the same complex, and differs from identity. -/
example : imageMapSeven ≠ 𝟙 imageQuotient := by
  intro h
  have hv := congrArg (fun f : imageQuotient ⟶ imageQuotient =>
    (f.f 2).hom (imageClass 1)) h
  rw [imageMapSeven_value, mul_one] at hv
  change imageClass 7 = imageClass 1 at hv
  exact imageClass_seven_ne_one hv

end PositivePairingZModTwelveNonidentityTests
