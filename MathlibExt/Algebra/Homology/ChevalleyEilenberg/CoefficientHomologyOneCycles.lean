/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.CoefficientHomologyDegreeZero
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Degree-one CE coefficient cycles as tensors killed by the action

For arbitrary Lie coefficients, the degree-one differential is minus
the action map `L ⊗ M → M`. The native exterior degree-one equivalence
therefore identifies the actual cycles with the kernel of that action.
The chosen homology projection gives a surjective class map from this
kernel. No flatness, projectivity or trivial-action hypothesis is used.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

universe u v w

namespace ChevalleyEilenberg.CoefficientHomologyOne

variable (R : Type u) [CommRing R]
variable (L : Type v) [LieRing L] [LieAlgebra R L]
variable (M : Type w) [AddCommGroup M] [Module R M]
  [LieRingModule L M] [LieModule R L M]
local notation "C" => coefficientComplex R L M

/-- The actual tensor action of the Lie algebra on its coefficient module. -/
abbrev action : L ⊗[R] M →ₗ[R] M := (LieModule.toModuleHom R L M).toLinearMap

/-- Degree-one coefficient chains have the native coordinates `L ⊗ M`. -/
def oneEquiv : C.X 1 ≃ₗ[R] L ⊗[R] M := (exteriorPower.oneEquiv R L).rTensor M

/-- A decomposable degree-one chain has its specified native tensor coordinates. -/
@[simp] theorem oneEquiv_generator_tmul (x : L) (m : M) :
    oneEquiv R L M (HomologyOne.generator R L x ⊗ₜ[R] m) = x ⊗ₜ[R] m := by
  change (exteriorPower.oneEquiv R L).rTensor M
    ((exteriorPower.oneEquiv R L).symm x ⊗ₜ[R] m) = _
  simp only [LinearEquiv.rTensor_tmul, LinearEquiv.apply_symm_apply]

/-- The inverse coordinates use the actual exterior generator. -/
@[simp] theorem oneEquiv_symm_tmul (x : L) (m : M) :
    (oneEquiv R L M).symm (x ⊗ₜ[R] m) = HomologyOne.generator R L x ⊗ₜ[R] m := by
  apply (oneEquiv R L M).injective
  rw [LinearEquiv.apply_symm_apply, oneEquiv_generator_tmul]

/-- The actual degree-one differential is minus the action in these coordinates. -/
theorem differential_eq_neg_action (p : C.X 1) :
    CoefficientHomologyZero.zeroEquiv R L M (C.d 1 0 p) =
      -action R L M (oneEquiv R L M p) := by
  obtain ⟨t, rfl⟩ := (oneEquiv R L M).symm.surjective p
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x m =>
      rw [oneEquiv_symm_tmul, coefficientComplex_d_succ]
      simpa only [oneEquiv_generator_tmul, LieModule.toModuleHom_apply] using
        CoefficientHomologyZero.differential_action R L M x m
  | add p q hp hq =>
      simpa only [map_add, neg_add_rev, add_comm] using congrArg₂ (· + ·) hp hq

/-- Exterior degree-one decomposable coordinates require no chosen basis. -/
@[simp] theorem oneEquiv_ιMulti_tmul (v : Fin 1 → L) (m : M) :
    oneEquiv R L M (exteriorPower.ιMulti R 1 v ⊗ₜ[R] m) = v 0 ⊗ₜ[R] m := by
  change (exteriorPower.oneEquiv R L).rTensor M _ = _
  rw [LinearEquiv.rTensor_tmul, exteriorPower.oneEquiv_ιMulti]

/-- A degree-one chain is a cycle precisely when its tensor action vanishes. -/
theorem differential_eq_zero_iff (p : C.X 1) :
    C.d 1 0 p = 0 ↔ action R L M (oneEquiv R L M p) = 0 := by
  rw [← (CoefficientHomologyZero.zeroEquiv R L M).map_eq_zero_iff,
    differential_eq_neg_action, neg_eq_zero]

/-- The concrete degree-one coefficient cycles are the action kernel. -/
abbrev TensorCycles := LinearMap.ker (action R L M)

/-- The native cycle inclusion followed by exterior coordinates lands in the action kernel. -/
def cyclesToTensor : C.cycles 1 →ₗ[R] TensorCycles R L M :=
  ((oneEquiv R L M).toLinearMap.comp (C.iCycles 1).hom).codRestrict _ (fun z => by
    apply (differential_eq_zero_iff R L M _).mp
    exact congrArg (fun f => f z) (C.iCycles_d 1 0))

/-- Tensor cycles return to actual cycles through the native module-kernel isomorphism. -/
def tensorToCycles : TensorCycles R L M →ₗ[R] C.cycles 1 :=
  ((C.sc 1).moduleCatCyclesIso.inv).hom.comp
    (((oneEquiv R L M).symm.toLinearMap.comp (TensorCycles R L M).subtype).codRestrict
      (C.d 1 0).hom.ker (fun p => by
        apply (differential_eq_zero_iff R L M _).mpr
        simpa only [LinearEquiv.apply_symm_apply] using p.property))

/-- Returning a tensor cycle recovers its actual degree-one chain. -/
@[simp] theorem iCycles_tensorToCycles (p : TensorCycles R L M) :
    C.iCycles 1 (tensorToCycles R L M p) = (oneEquiv R L M).symm p := by
  let q : (C.d 1 0).hom.ker :=
    ⟨(oneEquiv R L M).symm p, (differential_eq_zero_iff R L M _).mpr
      (by simpa only [LinearEquiv.apply_symm_apply] using p.property)⟩
  exact congrArg (fun f => f q) (C.sc 1).moduleCatCyclesIso_inv_iCycles

/-- The action-kernel and actual-cycle maps are inverse on tensors. -/
theorem cyclesToTensor_tensorToCycles (p : TensorCycles R L M) :
    cyclesToTensor R L M (tensorToCycles R L M p) = p := by
  apply Subtype.ext
  change oneEquiv R L M (C.iCycles 1 (tensorToCycles R L M p)) = p.val
  rw [iCycles_tensorToCycles, LinearEquiv.apply_symm_apply]

/-- The same maps are inverse on the chosen native cycles. -/
theorem tensorToCycles_cyclesToTensor (z : C.cycles 1) :
    tensorToCycles R L M (cyclesToTensor R L M z) = z := by
  apply (ModuleCat.mono_iff_injective (C.iCycles 1)).mp inferInstance
  rw [iCycles_tensorToCycles]
  exact (oneEquiv R L M).symm_apply_apply (C.iCycles 1 z)

/-- Native degree-one cycles are the actual kernel of the tensor action. -/
def cyclesEquiv : C.cycles 1 ≃ₗ[R] TensorCycles R L M :=
  LinearEquiv.ofLinearMap (cyclesToTensor R L M) (tensorToCycles R L M)
    (by ext p; exact cyclesToTensor_tensorToCycles R L M p)
    (by ext z; exact tensorToCycles_cyclesToTensor R L M z)

/-- The native homology class of a tensor cycle. -/
def classMap : TensorCycles R L M →ₗ[R] C.homology 1 :=
  (C.homologyπ 1).hom.comp (cyclesEquiv R L M).symm.toLinearMap

/-- Every actual degree-one coefficient homology class has an action-kernel representative. -/
theorem classMap_surjective : Function.Surjective (classMap R L M) :=
  ((ModuleCat.epi_iff_surjective (C.homologyπ 1)).mp inferInstance).comp
    (cyclesEquiv R L M).symm.surjective

/-- A coefficient killed by a Lie element gives an actual decomposable tensor cycle. -/
def pureCycle (x : L) (m : M) (h : ⁅x, m⁆ = 0) : TensorCycles R L M :=
  ⟨x ⊗ₜ[R] m, by simpa only [action, LieModule.toModuleHom_apply] using h⟩

/-- The native class of a decomposable action-kernel cycle. -/
abbrev classOf (x : L) (m : M) (h : ⁅x, m⁆ = 0) : C.homology 1 :=
  classMap R L M (pureCycle R L M x m h)

end ChevalleyEilenberg.CoefficientHomologyOne
