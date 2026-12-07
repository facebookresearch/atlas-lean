/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.CoefficientHomologyDegreeZero
public import Mathlib.Algebra.Category.ModuleCat.Kernels
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# The actual degree-zero CE coefficient cokernel

The native class projection from the degree-zero coefficient object is
the categorical cokernel of the first coefficient differential. The
native quotient by that differential's range is therefore linearly
equivalent to the actual chosen homology object. Both directions are
characterized by the actual class projection and quotient map.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace ChevalleyEilenberg.CoefficientHomologyZero

variable (R : Type u) [CommRing R]
variable (L : Type v) [LieRing L] [LieAlgebra R L]
variable (M : Type w) [AddCommGroup M] [Module R M]
  [LieRingModule L M] [LieModule R L M]
local notation "C" => coefficientComplex R L M
local notation "MC" => ModuleCat.{max u v w} R

/-- The actual class projection is a native categorical cokernel of the first differential. -/
def projectionIsCokernel :
    IsColimit (CokernelCofork.ofπ (projection R L M) (d_one_projection R L M)) := by
  letI : IsIso (C.iCycles 0) := C.isIso_iCycles 0 0 rfl (d_zero_zero R L M)
  letI : Epi (projection R L M) := by unfold projection; infer_instance
  apply CokernelCofork.IsColimit.ofπ'
  intro N f hf
  let h := C.homologyIsCokernel 1 0 rfl
  let k := CokernelCofork.IsColimit.desc' h (C.iCycles 0 ≫ f) (by
    rw [← Category.assoc, C.toCycles_i, hf])
  refine ⟨k.1, ?_⟩
  apply (cancel_epi (C.iCycles 0)).mp
  rw [iCycles_projection_assoc]
  exact k.2

/-- The actual first differential range in the canonical degree-zero coefficient object. -/
abbrev boundaryRange : Submodule R (C.X 0) := (C.d 1 0).hom.range

/-- The native differential-range quotient, in the original coefficient-object universe. -/
abbrev BoundaryQuotient := C.X 0 ⧸ boundaryRange R L M

/-- Native homology descends to the actual quotient by the first differential range. -/
def toBoundaryQuotient : C.homology 0 ⟶ ModuleCat.of R (BoundaryQuotient R L M) :=
  (CokernelCofork.IsColimit.desc' (projectionIsCokernel R L M)
    (ModuleCat.ofHom (boundaryRange R L M).mkQ)
    (ModuleCat.hom_ext (LinearMap.range_mkQ_comp (C.d 1 0).hom))).1

/-- The homology-to-quotient comparison retains the actual class and quotient maps. -/
@[simp] theorem toBoundaryQuotient_projection (a : C.X 0) :
    toBoundaryQuotient R L M (projection R L M a) = (boundaryRange R L M).mkQ a := by
  exact congrArg (fun f => f a)
    (CokernelCofork.IsColimit.desc' (projectionIsCokernel R L M)
      (ModuleCat.ofHom (boundaryRange R L M).mkQ)
      (ModuleCat.hom_ext (LinearMap.range_mkQ_comp (C.d 1 0).hom))).2

/-- The actual class projection gives the reverse native quotient map. -/
def fromBoundaryQuotient : BoundaryQuotient R L M →ₗ[R] C.homology 0 :=
  (boundaryRange R L M).liftQ (projection R L M).hom
    (LinearMap.range_le_ker_iff.mpr (ModuleCat.hom_ext_iff.mp (d_one_projection R L M)))

/-- The quotient-to-homology map retains the actual native class of every representative. -/
@[simp] theorem fromBoundaryQuotient_mkQ (a : C.X 0) :
    fromBoundaryQuotient R L M ((boundaryRange R L M).mkQ a) = projection R L M a :=
  LinearMap.congr_fun ((boundaryRange R L M).liftQ_mkQ (projection R L M).hom _) a

/-- The two actual quotient comparisons are inverse on native homology. -/
theorem fromBoundaryQuotient_toBoundaryQuotient (z : C.homology 0) :
    fromBoundaryQuotient R L M (toBoundaryQuotient R L M z) = z := by
  obtain ⟨m, rfl⟩ := classMap_surjective R L M z
  change fromBoundaryQuotient R L M
    (toBoundaryQuotient R L M (projection R L M ((zeroEquiv R L M).symm m))) = _
  rw [toBoundaryQuotient_projection, fromBoundaryQuotient_mkQ]

/-- The two actual quotient comparisons are inverse on the native differential-range quotient. -/
theorem toBoundaryQuotient_fromBoundaryQuotient (z : BoundaryQuotient R L M) :
    toBoundaryQuotient R L M (fromBoundaryQuotient R L M z) = z := by
  obtain ⟨a, rfl⟩ := (boundaryRange R L M).mkQ_surjective z
  rw [fromBoundaryQuotient_mkQ, toBoundaryQuotient_projection]

/-- Actual native degree-zero CE coefficient homology is the quotient by the first boundary range. -/
def boundaryQuotientEquiv : C.homology 0 ≃ₗ[R] BoundaryQuotient R L M :=
  LinearEquiv.ofLinearMap (toBoundaryQuotient R L M).hom (fromBoundaryQuotient R L M)
    (by ext z; exact toBoundaryQuotient_fromBoundaryQuotient R L M z)
    (by ext z; exact fromBoundaryQuotient_toBoundaryQuotient R L M z)

/-- The quotient equivalence has the specified actual value on every coefficient class. -/
@[simp] theorem boundaryQuotientEquiv_classOf (m : M) :
    boundaryQuotientEquiv R L M (classOf R L M m) =
      (boundaryRange R L M).mkQ ((zeroEquiv R L M).symm m) :=
  toBoundaryQuotient_projection R L M _

end ChevalleyEilenberg.CoefficientHomologyZero
