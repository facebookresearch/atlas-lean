/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.ZeroFamilyConstantValues
public import MathlibExtTest.Algebra.Homology.DerivedCoextensionDyadicData
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public meta import Lean.Elab.Tactic.Omega

/-!
# Actual nonzero dyadic coextension values in every unbounded degree

The family consists of the actual injective integer module Q/Z in every
integer degree, with zero differential. The earned varying-degree product
chart proves K-injectivity of its original constant-system complex. Its
original cohomology is nonzero in every degree, so no lower bound is used.

The existing actual derived right-adjoint comparison computes both orders
of native Rlim and coextension. The original half-period is read as the
same nonzero coefficient in every integer degree through the new direct
family charts. No result equivalence, boundedness or replacement is assumed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite CochainComplex

namespace UnboundedDyadicCoextensionValues

abbrev C := DerivedCoextensionDyadicData.C
abbrev D := DerivedCoextensionDyadicData.D
abbrev M := DerivedCoextensionDyadicData.M
abbrev F := DerivedCoextensionDyadicData.F
abbrev L := DerivedCoextensionDyadicData.L
abbrev adj := DerivedCoextensionDyadicData.adj
abbrev X (_ : ℤ) : C := M
abbrev I := ZeroFamilyConstantModels.complex X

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

abbrev H (q : ℤ) := SequentialDerivedAdjointModels.homologyFunctor (D := D) q
abbrev leftDerived := SequentialDerivedAdjointComparison.RlimC (C := C) ⋙
  SequentialDerivedAdjointComparison.RF (F := F)
abbrev rightDerived := SequentialDerivedAdjointComparison.RsysF (F := F) ⋙
  SequentialDerivedAdjointComparison.RlimD (D := D)

def leftClass (q : ℤ) : (H q).obj (leftDerived.obj (DerivedCategory.Q.obj I)) :=
  (ZeroFamilyConstantValues.leftValueIso (F := F) X q).inv.hom DerivedCoextensionDyadicData.coefficient

def rightClass (q : ℤ) : (H q).obj (rightDerived.obj (DerivedCategory.Q.obj I)) :=
  ((H q).map ((SequentialDerivedAdjointComparison.comparison adj).hom.app
    (DerivedCategory.Q.obj I))).hom (leftClass q)

theorem leftClass_read (q : ℤ) :
    (ZeroFamilyConstantValues.leftValueIso (F := F) X q).hom.hom (leftClass q) =
      DerivedCoextensionDyadicData.coefficient := ModuleCat.hom_inv_apply _ _

theorem rightClass_read (q : ℤ) :
    (ZeroFamilyConstantValues.rightValueIso adj X q).hom.hom (rightClass q) =
      DerivedCoextensionDyadicData.coefficient := by
  change ((H q).map ((SequentialDerivedAdjointComparison.comparison adj).hom.app
      (DerivedCategory.Q.obj I)) ≫
    (ZeroFamilyConstantValues.rightValueIso adj X q).hom).hom (leftClass q) = _
  rw [ZeroFamilyConstantValues.comparison_value]
  exact leftClass_read q

theorem rightClass_ne_zero (q : ℤ) : rightClass q ≠ 0 := by
  intro h
  exact DerivedCoextensionDyadicData.coefficient_ne_zero (by rw [← rightClass_read q, h, map_zero])

/-- Every actual unbounded coefficient value has its original dyadic input-one readout. -/
theorem rightClass_read_one (q : ℤ) :
    ((ZeroFamilyConstantValues.rightValueIso adj X q).hom.hom (rightClass q))
      (1 : DerivedCoextensionDyadicData.k) = DerivedCoextensionDyadicData.half := by
  rw [rightClass_read, DerivedCoextensionDyadicData.coefficient_read_one]

theorem M_not_isZero : ¬ IsZero M := by
  intro h
  exact DerivedCoextensionDyadicData.half_ne_zero
    (congrArg (fun f => f.hom DerivedCoextensionDyadicData.half) (h.eq_of_src (𝟙 _) 0))

theorem constantM_not_isZero : ¬ IsZero ((SequentialConstantAdjunction.constant (C := C)).obj M) := by
  intro h
  exact M_not_isZero (((evaluation ℕᵒᵖ C).obj (op 0)).map_isZero h)

theorem original_homology_not_isZero (q : ℤ) : ¬ IsZero (I.homology q) := by
  intro h
  exact constantM_not_isZero ((Iso.isZero_iff (ZeroDifferentialFamily.homologyIso
    (ZeroFamilyConstantModels.family X) q)).mp h)

theorem original_not_isStrictlyGE (d : ℤ) : ¬ I.IsStrictlyGE d := by
  intro h
  haveI := h
  exact constantM_not_isZero (I.isZero_of_isStrictlyGE d (d - 1) (by omega))

example : IsIso (AbelianInverseSystemDerivedLimit.unit I) :=
  ZeroFamilyConstantModels.Rlim_unit_isIso X

example : IsIso ((SequentialDerivedAdjointComparison.leftUnit (F := F)).app I) :=
  ZeroFamilyConstantModels.left_unit_isIso X

example : IsIso ((SequentialDerivedAdjointComparison.rightUnit (F := F)).app I) :=
  ZeroFamilyConstantModels.right_unit_isIso adj X

end UnboundedDyadicCoextensionValues
