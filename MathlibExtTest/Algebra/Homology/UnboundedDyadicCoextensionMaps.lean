/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExtTest.Algebra.Homology.UnboundedDyadicCoextensionValues
public import MathlibExt.Algebra.Homology.ZeroFamilyConstantCoefficientValues
public import MathlibExt.Algebra.Homology.ZeroFamilyConstantRlimValues
public import MathlibExt.Algebra.Homology.ZeroDifferentialFamilyRigidity
public import Mathlib.Algebra.Homology.Linear

/-!
# Actual unbounded doubling maps before and after dyadic coextension

The original constant-system map doubles the injective Q/Z coefficient in
every integer degree. It is nonzero and is not homotopic to zero on the
literal zero-differential system complex. Original Rlim homology retains
that doubling map under the earned direct constant-family values.

Coextension to F2 kills the entire original multiplication-by-two map.
The native composed units consequently give zero actual derived maps in
both limit/coefficient orders, on this genuinely unbounded complex. Their
readouts kill the existing nonzero all-degree dyadic classes, whereas the
native comparison retains the original half-period. This uses the actual
nonexact coefficient functor, with no assumed output map or equivalence.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite CochainComplex

namespace UnboundedDyadicCoextensionMaps

open UnboundedDyadicCoextensionValues

local instance : HasDerivedCategory C := HasDerivedCategory.standard
local instance : HasDerivedCategory D := HasDerivedCategory.standard
local instance : HasDerivedCategory (ℕᵒᵖ ⥤ C) := HasDerivedCategory.standard
local instance : HasDerivedCategory (ℕᵒᵖ ⥤ D) := HasDerivedCategory.standard
local instance : EnoughInjectives (ℕᵒᵖ ⥤ C) := CategoryTheory.InverseTower.enoughInjectives_inverseTower
local instance : CountableAB4Star (ℕᵒᵖ ⥤ C) where
  ofShape J := by infer_instance
local instance degree_injective (q : ℤ) : Injective (I.X q) :=
  SequentialConstantAdjunction.constant_injective M
local instance : I.IsKInjective :=
  ZeroDifferentialFamilyProduct.complex_isKInjective (ZeroFamilyConstantModels.family X)

def twice : I ⟶ I := ZeroFamilyConstantMaps.map (fun _ => DerivedCoextensionDyadicData.twice)

theorem twice_eq_zsmul : twice = (2 : ℤ) • 𝟙 I := by
  ext q n
  rfl

/-- Original all-degree Rlim homology retains the literal doubling map. -/
@[reassoc]
theorem Rlim_twice_value (q : ℤ) :
    (ZeroFamilyConstantRlimValues.H (C := C) q).map
        ((AbelianInverseSystemDerivedLimit.derivedLimit (C := C)).map (DerivedCategory.Q.map twice)) ≫
        (ZeroFamilyConstantRlimValues.homologyValueIso X q).hom =
      (ZeroFamilyConstantRlimValues.homologyValueIso X q).hom ≫ DerivedCoextensionDyadicData.twice :=
  ZeroFamilyConstantRlimValues.homology_map_value (fun _ => DerivedCoextensionDyadicData.twice) q

theorem original_twice_ne_zero : twice ≠ 0 := by
  intro h
  have hM : DerivedCoextensionDyadicData.twice = 0 :=
    congrArg (fun f : I ⟶ I => (f.f 0).app (op 0)) h
  have hid : (𝟙 M : M ⟶ M) = 0 := by
    apply (cancel_epi DerivedCoextensionDyadicData.twice).1
    rw [hM, zero_comp, zero_comp]
  exact DerivedCoextensionDyadicData.half_ne_zero
    (congrArg (fun f : M ⟶ M => f.hom DerivedCoextensionDyadicData.half) hid)

theorem original_twice_not_homotopic_zero : ¬ Nonempty (Homotopy twice 0) := by
  intro h
  exact original_twice_ne_zero ((ZeroDifferentialFamilyRigidity.homotopy_iff_eq twice 0).mp h)

abbrev ordinaryLeft := SequentialDerivedAdjointComparison.limC (C := C) ⋙ F

theorem ordinary_twice_zero :
    (ordinaryLeft.mapHomologicalComplex (ComplexShape.up ℤ)).map twice = 0 := by
  rw [twice_eq_zsmul]
  apply HomologicalComplex.hom_ext
  intro q
  change F.map ((SequentialDerivedAdjointComparison.limC (C := C)).map
    (((2 : ℤ) • 𝟙 I).f q)) = 0
  rw [HomologicalComplex.smul_f_apply, HomologicalComplex.id_f,
    Functor.map_zsmul, Functor.map_id]
  exact DerivedCoextensionDyadicData.coextension_twice_map_zero _

/-- The original native unit computes this unbounded model and forces
the actual left-derived map, not merely its homology, to be zero. -/
theorem leftDerived_twice_zero : leftDerived.map (DerivedCategory.Q.map twice) = 0 := by
  haveI := SequentialDerivedAdjointModels.leftUnit_isIso (F := F) I
  apply (cancel_epi ((SequentialDerivedAdjointComparison.leftUnit (F := F)).app I)).1
  have h := (SequentialDerivedAdjointComparison.leftUnit (F := F)).naturality twice
  change DerivedCategory.Q.map ((ordinaryLeft.mapHomologicalComplex (ComplexShape.up ℤ)).map twice) ≫
      (SequentialDerivedAdjointComparison.leftUnit (F := F)).app I =
    (SequentialDerivedAdjointComparison.leftUnit (F := F)).app I ≫
      leftDerived.map (DerivedCategory.Q.map twice) at h
  rw [ordinary_twice_zero, Functor.map_zero, zero_comp] at h
  simpa only [comp_zero] using h.symm

theorem rightDerived_twice_zero : rightDerived.map (DerivedCategory.Q.map twice) = 0 := by
  apply (cancel_epi ((SequentialDerivedAdjointComparison.comparison adj).hom.app
    (DerivedCategory.Q.obj I))).1
  have h := (SequentialDerivedAdjointComparison.comparison adj).hom.naturality
    (DerivedCategory.Q.map twice)
  rw [leftDerived_twice_zero, zero_comp] at h
  simpa only [comp_zero] using h.symm

/-- Both literal family-map readouts agree with the original zero
coextension of multiplication by two in every integer degree. -/
@[reassoc]
theorem left_twice_value (q : ℤ) :
    (H q).map (leftDerived.map (DerivedCategory.Q.map twice)) ≫
      (ZeroFamilyConstantValues.leftValueIso (F := F) X q).hom = 0 := by
  rw [ZeroFamilyConstantValueMaps.leftValueIso_naturality]
  rw [DerivedCoextensionDyadicData.coextension_twice_zero, comp_zero]

@[reassoc]
theorem right_twice_value (q : ℤ) :
    (H q).map (rightDerived.map (DerivedCategory.Q.map twice)) ≫
      (ZeroFamilyConstantValues.rightValueIso adj X q).hom = 0 := by
  rw [ZeroFamilyConstantValueMaps.rightValueIso_naturality adj]
  rw [DerivedCoextensionDyadicData.coextension_twice_zero, comp_zero]

theorem leftClass_twice (q : ℤ) :
    ((H q).map (leftDerived.map (DerivedCategory.Q.map twice))).hom (leftClass q) = 0 := by
  rw [leftDerived_twice_zero, Functor.map_zero]
  rfl

theorem rightClass_twice (q : ℤ) :
    ((H q).map (rightDerived.map (DerivedCategory.Q.map twice))).hom (rightClass q) = 0 := by
  rw [rightDerived_twice_zero, Functor.map_zero]
  rfl

theorem rightClass_identity (q : ℤ) :
    (𝟙 ((H q).obj (rightDerived.obj (DerivedCategory.Q.obj I)))).hom (rightClass q) ≠ 0 :=
  rightClass_ne_zero q

end UnboundedDyadicCoextensionMaps
