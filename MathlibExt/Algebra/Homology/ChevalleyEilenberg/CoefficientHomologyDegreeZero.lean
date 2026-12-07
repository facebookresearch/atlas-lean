/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.CoefficientComplex
public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.HomologyDegreeOne
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

/-!
# Actual degree-zero CE coefficient classes

The canonical degree-zero exterior equivalence identifies the degree-zero
coefficient object with the coefficient module. The native cycles
isomorphism and homology projection therefore define a surjective linear
class map from the coefficient module to its actual degree-zero CE
homology. The degree-one boundary is minus the Lie action, so this class
map annihilates every actual action value. These statements use arbitrary
Lie coefficients and require no flatness or projectivity hypotheses.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

universe u v w

namespace ChevalleyEilenberg.CoefficientHomologyZero

variable (R : Type u) [CommRing R]
variable (L : Type v) [LieRing L] [LieAlgebra R L]
variable (M : Type w) [AddCommGroup M] [Module R M]
  [LieRingModule L M] [LieModule R L M]
local notation "C" => coefficientComplex R L M

/-- The actual degree-zero coefficient object is canonically equivalent to the coefficient module. -/
def zeroEquiv : C.X 0 ≃ₗ[R] M :=
  (exteriorPower.zeroEquiv R L).rTensor M ≪≫ₗ TensorProduct.lid R M

/-- The actual degree-zero outgoing differential is zero by the nonnegative complex shape. -/
theorem d_zero_zero : C.d 0 0 = 0 :=
  coefficientComplex_d_eq_zero R L M 0 0 (by decide)

/-- The actual native class projection from the degree-zero coefficient object. -/
def projection : C.X 0 ⟶ C.homology 0 :=
  (C.iCyclesIso 0 0 rfl (d_zero_zero R L M)).inv ≫ C.homologyπ 0

/-- This projection restricts to the existing native cycle class map. -/
@[reassoc (attr := simp)] theorem iCycles_projection :
    C.iCycles 0 ≫ projection R L M = C.homologyπ 0 := by
  simp only [projection, ← Category.assoc, HomologicalComplex.iCyclesIso_hom_inv_id,
    Category.id_comp]

/-- The actual degree-one boundary is annihilated by the degree-zero native class projection. -/
@[reassoc (attr := simp)] theorem d_one_projection : C.d 1 0 ≫ projection R L M = 0 := by
  rw [← C.toCycles_i 1 0, Category.assoc, iCycles_projection,
    C.toCycles_comp_homologyπ 1 0]

/-- The actual linear map from coefficient values to native degree-zero CE homology classes. -/
def classMap : M →ₗ[R] C.homology 0 :=
  (projection R L M).hom.comp (zeroEquiv R L M).symm.toLinearMap

/-- The native degree-zero CE homology class of a coefficient value. -/
abbrev classOf (m : M) : C.homology 0 := classMap R L M m

/-- Every native degree-zero coefficient homology class has a coefficient representative. -/
theorem classMap_surjective : Function.Surjective (classMap R L M) := by
  have hπ := (ModuleCat.epi_iff_surjective (C.homologyπ 0)).mp inferInstance
  change Function.Surjective (fun m : M => C.homologyπ 0
    ((C.iCyclesIso 0 0 rfl (d_zero_zero R L M)).inv ((zeroEquiv R L M).symm m)))
  exact hπ.comp
    ((C.iCyclesIso 0 0 rfl (d_zero_zero R L M)).toLinearEquiv.symm.surjective.comp
      (zeroEquiv R L M).symm.surjective)

/-- The actual first boundary has value minus the actual Lie action under the native zero equivalence. -/
theorem differential_action (x : L) (m : M) :
    zeroEquiv R L M
      (coefficientDifferential R L M 0 (HomologyOne.generator R L x ⊗ₜ[R] m)) = -⁅x, m⁆ := by
  rw [coefficientDifferential_eq_bracket_add_action, HomologyOne.differential_zero]
  simp only [LinearMap.add_apply, LinearMap.rTensor_tmul, LinearMap.zero_apply,
    TensorProduct.zero_tmul, zero_add]
  rw [HomologyOne.generator_eq_ιMulti]
  exact coefficientActionBoundary_zero_lid R L M (fun _ => x) m

/-- Actual degree-zero CE coefficient classes annihilate every Lie action value. -/
@[simp] theorem classOf_lie (x : L) (m : M) : classOf R L M ⁅x, m⁆ = 0 := by
  have h := congrArg (fun f => f (HomologyOne.generator R L x ⊗ₜ[R] m))
    (d_one_projection R L M)
  rw [coefficientComplex_d_succ] at h
  change projection R L M
    (coefficientDifferential R L M 0 (HomologyOne.generator R L x ⊗ₜ[R] m)) = 0 at h
  have hd : coefficientDifferential R L M 0 (HomologyOne.generator R L x ⊗ₜ[R] m) =
      (zeroEquiv R L M).symm (-⁅x, m⁆) := by
    apply (zeroEquiv R L M).injective
    rw [differential_action, LinearEquiv.apply_symm_apply]
  rw [hd] at h
  change classMap R L M (-⁅x, m⁆) = 0 at h
  rw [map_neg] at h
  exact neg_eq_zero.mp h

end ChevalleyEilenberg.CoefficientHomologyZero
