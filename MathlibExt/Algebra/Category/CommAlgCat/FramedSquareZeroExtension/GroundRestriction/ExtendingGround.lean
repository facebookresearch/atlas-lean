/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.GroundRestriction.Basic
public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.BaseHom

/-!
# An extension over its own extending ring

The actual projection E → S equips S with an E-algebra structure. The same
extension, with extending E-algebra E, retains its original square-zero
kernel and S-linear framing. This uses the existing projection and does not
equip E with an S-algebra structure.

Restriction along k → E recovers the original extension over an actual
identity-function base isomorphism. Both base-relative maps are constructed
from the original projection and framing; no algebra section is used.
-/

@[expose] public noncomputable section

universe uk u

open CategoryTheory

namespace CommAlgCat.FramedSquareZeroExtension

variable {k : Type uk} [CommRing k] {S : CommAlgCat.{u} k} {M : ModuleCat.{u} ↥S}

/-- The original base ring, regarded as an algebra over the actual extending ring. -/
def extendingGroundBase (e : FramedSquareZeroExtension S M) : CommAlgCat.{u} ↥e.E :=
  letI := e.proj.hom.toRingHom.toAlgebra
  CommAlgCat.of ↥e.E ↥S

/-- The structural map from the extending ground is the actual projection. -/
@[simp]
theorem extendingGroundBase_algebraMap (e : FramedSquareZeroExtension S M) (x : ↥e.E) :
    algebraMap ↥e.E ↥e.extendingGroundBase x = e.proj.hom x := rfl

/-- Regard the original framed extension as an extension over its own extending ring. -/
def overExtendingAlgebra (e : FramedSquareZeroExtension S M) :
    FramedSquareZeroExtension e.extendingGroundBase M := by
  letI := e.proj.hom.toRingHom.toAlgebra
  exact
    { E := CommAlgCat.of ↥e.E ↥e.E
      proj := CommAlgCat.ofHom (Algebra.ofId ↥e.E ↥S)
      ker := e.ker
      proj_surj := e.proj_surj
      ker_eq := e.ker_eq
      sqZero := e.sqZero
      kerMod := e.kerMod
      smul_eq_lift_mul := e.smul_eq_lift_mul
      kerIso := e.kerIso }

/-- The actual extending ring has the original carrier and multiplication. -/
@[simp]
theorem overExtendingAlgebra_E (e : FramedSquareZeroExtension S M) :
    e.overExtendingAlgebra.E = CommAlgCat.of ↥e.E ↥e.E := rfl

/-- The extending-ground projection is the original projection function. -/
@[simp]
theorem overExtendingAlgebra_proj_apply (e : FramedSquareZeroExtension S M) (x : ↥e.E) :
    e.overExtendingAlgebra.proj.hom x = e.proj.hom x := rfl

/-- The actual original framing element is retained. -/
@[simp]
theorem overExtendingAlgebra_framingInclusion_apply (e : FramedSquareZeroExtension S M)
    (m : M.carrier) : e.overExtendingAlgebra.framingInclusion m = e.framingInclusion m := rfl

/-- Restriction from E to k gives the original base through its actual identity function. -/
def extendingGroundRecoveryBaseIso (e : FramedSquareZeroExtension S M) :
    (CommAlgCat.restrictScalars (algebraMap k ↥e.E)).obj e.extendingGroundBase ≅ S where
  hom := CommAlgCat.ofHom
    { toRingHom := RingHom.id ↥S
      commutes' := by
        intro c
        change e.proj.hom (algebraMap k ↥e.E c) = algebraMap k ↥S c
        exact e.proj.hom.commutes c }
  inv := CommAlgCat.ofHom
    { toRingHom := RingHom.id ↥S
      commutes' := by
        intro c
        change algebraMap k ↥S c = e.proj.hom (algebraMap k ↥e.E c)
        exact (e.proj.hom.commutes c).symm }
  hom_inv_id := by
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro s
    rfl
  inv_hom_id := by
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro s
    rfl

/-- The recovery base isomorphism keeps each original base element. -/
@[simp]
theorem extendingGroundRecoveryBaseIso_hom_apply (e : FramedSquareZeroExtension S M)
    (s : ↥S) : e.extendingGroundRecoveryBaseIso.hom.hom s = s := rfl

/-- Its inverse also keeps each original base element. -/
@[simp]
theorem extendingGroundRecoveryBaseIso_inv_apply (e : FramedSquareZeroExtension S M)
    (s : ↥S) : e.extendingGroundRecoveryBaseIso.inv.hom s = s := rfl

/-- The native restricted coefficient map for the actual recovery base isomorphism. -/
def extendingGroundRecoveryCoefficient (e : FramedSquareZeroExtension S M) :
    M ⟶ (ModuleCat.restrictScalars e.extendingGroundRecoveryBaseIso.hom.hom.toRingHom).obj M :=
  ModuleCat.ofHom
    { toFun := fun m => m
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

/-- The coefficient comparison has its original actual value. -/
@[simp]
theorem extendingGroundRecoveryCoefficient_apply (e : FramedSquareZeroExtension S M)
    (m : M.carrier) : e.extendingGroundRecoveryCoefficient m = m := rfl

/-- The actual recovery map retains the original extending-ring function and framing square. -/
def extendingGroundRecovery (e : FramedSquareZeroExtension S M) :
    BaseHom e.extendingGroundRecoveryBaseIso.hom e.extendingGroundRecoveryCoefficient
      (e.overExtendingAlgebra.restrictGround (algebraMap k ↥e.E)) e where
  hom := CommAlgCat.ofHom
    { toRingHom := RingHom.id ↥e.E
      commutes' := fun _ => rfl }
  comm := by
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro x
    rfl
  frame x hx := by
    apply congrArg e.kerIso
    apply Subtype.ext
    rfl

/-- The recovery map has the original extending-algebra value. -/
@[simp]
theorem extendingGroundRecovery_apply (e : FramedSquareZeroExtension S M) (x : ↥e.E) :
    e.extendingGroundRecovery.hom.hom x = x := rfl

/-- The coefficient comparison in the inverse direction is also the actual identity function. -/
def extendingGroundRecoveryInvCoefficient (e : FramedSquareZeroExtension S M) :
    M ⟶ (ModuleCat.restrictScalars e.extendingGroundRecoveryBaseIso.inv.hom.toRingHom).obj M :=
  ModuleCat.ofHom
    { toFun := fun m => m
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

/-- The inverse actual base-relative recovery map needs no choice of algebra section. -/
def extendingGroundRecoveryInv (e : FramedSquareZeroExtension S M) :
    BaseHom e.extendingGroundRecoveryBaseIso.inv e.extendingGroundRecoveryInvCoefficient e
      (e.overExtendingAlgebra.restrictGround (algebraMap k ↥e.E)) where
  hom := CommAlgCat.ofHom
    { toRingHom := RingHom.id ↥e.E
      commutes' := fun _ => rfl }
  comm := by
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro x
    rfl
  frame x hx := by
    apply congrArg e.kerIso
    apply Subtype.ext
    rfl

/-- The inverse recovery map retains the original extending-ring element. -/
@[simp]
theorem extendingGroundRecoveryInv_apply (e : FramedSquareZeroExtension S M) (x : ↥e.E) :
    e.extendingGroundRecoveryInv.hom.hom x = x := rfl

/-- The two actual recovery functions compose to the original extending-ring identity. -/
theorem extendingGroundRecovery_inverse_apply (e : FramedSquareZeroExtension S M) (x : ↥e.E) :
    e.extendingGroundRecoveryInv.hom.hom (e.extendingGroundRecovery.hom.hom x) = x := rfl

end CommAlgCat.FramedSquareZeroExtension
