/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.CoefficientHomologyOneRelations
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# The native action-kernel presentation of coefficient H₁

The native short-complex homology isomorphism identifies the chosen
first coefficient homology with the differential-kernel quotient.
Transporting its kernel and boundary range through the actual exterior
coordinates gives the action kernel modulo the explicit CE relation
span. Both directions retain the chosen native cycle class map.
-/

@[expose] public section
noncomputable section

open CategoryTheory

universe u v w

namespace ChevalleyEilenberg.CoefficientHomologyOne

variable (R : Type u) [CommRing R]
variable (L : Type v) [LieRing L] [LieAlgebra R L]
variable (M : Type w) [AddCommGroup M] [Module R M]
  [LieRingModule L M] [LieModule R L M]
local notation "C" => coefficientComplex R L M

/-- The concrete action-kernel quotient by all actual CE degree-two relations. -/
abbrev Presentation := TensorCycles R L M ⧸ relationSpan R L M

/-- Native differential-kernel coordinates are the tensor action-kernel coordinates. -/
def kernelCoordinates : (C.sc 1).g.hom.ker ≃ₗ[R] TensorCycles R L M :=
  (C.sc 1).moduleCatCyclesIso.toLinearEquiv.symm ≪≫ₗ cyclesEquiv R L M

/-- The native map to the differential kernel transports to the actual tensor boundary map. -/
theorem kernelCoordinates_toCycles (p : C.X 2) :
    kernelCoordinates R L M ((C.sc 1).moduleCatToCycles p) = boundaryToTensor R L M p := by
  apply Subtype.ext
  change oneEquiv R L M
    (C.iCycles 1 ((C.sc 1).moduleCatCyclesIso.inv ((C.sc 1).moduleCatToCycles p))) = _
  exact congrArg (oneEquiv R L M)
    (congrArg (fun f => f ((C.sc 1).moduleCatToCycles p))
      (C.sc 1).moduleCatCyclesIso_inv_iCycles)

/-- The canonical kernel coordinates carry the native boundary range onto the relation span. -/
theorem kernelCoordinates_map_range :
    (C.sc 1).moduleCatToCycles.range.map (kernelCoordinates R L M).toLinearMap =
      relationSpan R L M := by
  have h : (kernelCoordinates R L M).toLinearMap.comp (C.sc 1).moduleCatToCycles =
      boundaryToTensor R L M := by
    ext p
    exact kernelCoordinates_toCycles R L M p
  rw [← LinearMap.range_comp, h, ← relationSpan_eq_boundaryRange]

/-- Actual native H₁ is the action kernel modulo the explicit CE relation span. -/
def presentationEquiv : C.homology 1 ≃ₗ[R] Presentation R L M :=
  (C.sc 1).moduleCatHomologyIso.toLinearEquiv ≪≫ₗ
    Submodule.Quotient.equiv (C.sc 1).moduleCatToCycles.range (relationSpan R L M)
      (kernelCoordinates R L M) (kernelCoordinates_map_range R L M)

/-- The earned presentation carries every actual cycle class to its own tensor quotient class. -/
@[simp] theorem presentationEquiv_classMap (p : TensorCycles R L M) :
    presentationEquiv R L M (classMap R L M p) = (relationSpan R L M).mkQ p := by
  have h := congrArg (fun f => f ((cyclesEquiv R L M).symm p))
    (C.sc 1).π_moduleCatCyclesIso_hom
  change (C.sc 1).moduleCatHomologyIso.hom (classMap R L M p) =
    (C.sc 1).moduleCatToCycles.range.mkQ
      ((C.sc 1).moduleCatCyclesIso.hom ((cyclesEquiv R L M).symm p)) at h
  change Submodule.Quotient.equiv _ _ (kernelCoordinates R L M) _
    ((C.sc 1).moduleCatHomologyIso.hom (classMap R L M p)) = _
  rw [h]
  change (relationSpan R L M).mkQ (cyclesEquiv R L M
    ((C.sc 1).moduleCatCyclesIso.inv
      ((C.sc 1).moduleCatCyclesIso.hom ((cyclesEquiv R L M).symm p)))) = _
  rw [(C.sc 1).moduleCatCyclesIso.toLinearEquiv.symm_apply_apply,
    LinearEquiv.apply_symm_apply]

/-- The reverse presentation map is the existing actual native cycle class. -/
@[simp] theorem presentationEquiv_symm_mkQ (p : TensorCycles R L M) :
    (presentationEquiv R L M).symm ((relationSpan R L M).mkQ p) = classMap R L M p := by
  apply (presentationEquiv R L M).injective
  rw [LinearEquiv.apply_symm_apply, presentationEquiv_classMap]

/-- An actual tensor cycle represents zero precisely when it lies in the relation span. -/
theorem classMap_eq_zero_iff (p : TensorCycles R L M) :
    classMap R L M p = 0 ↔ p ∈ relationSpan R L M := by
  rw [← (presentationEquiv R L M).map_eq_zero_iff, presentationEquiv_classMap,
    Submodule.Quotient.eq_zero_iff_mem]

/-- Two tensor cycles give the same native H₁ class precisely when their difference is a relation. -/
theorem classMap_eq_iff (p q : TensorCycles R L M) :
    classMap R L M p = classMap R L M q ↔ p - q ∈ relationSpan R L M := by
  rw [← sub_eq_zero, ← map_sub, classMap_eq_zero_iff]

/-- If the actual relation span vanishes, the native class map is a linear equivalence. -/
def cycleClassEquiv (h : relationSpan R L M = ⊥) :
    TensorCycles R L M ≃ₗ[R] C.homology 1 :=
  LinearEquiv.ofBijective (classMap R L M) ⟨by
    intro p q hpq
    have hp := (classMap_eq_iff R L M p q).mp hpq
    rw [h, Submodule.mem_bot] at hp
    exact sub_eq_zero.mp hp, classMap_surjective R L M⟩

end ChevalleyEilenberg.CoefficientHomologyOne
