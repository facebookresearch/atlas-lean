/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.HomologyDegreeOneDesc
public import Mathlib.Algebra.Lie.Solvable

/-!
# Native CE first homology and Lie algebra abelianization

The native derived Lie ideal is the linear span of brackets. The actual
degree-one CE class map annihilates this span. Its quotient descent and
the universal bracket-annihilating homology descent are inverse maps,
giving the actual first homology module as the Lie algebra abelianization.
The scalar and Lie-carrier universes remain independent; a native module
lift is used only to apply the categorical cokernel descent.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace ChevalleyEilenberg.HomologyOne

variable (R : Type u) [CommRing R]
variable (L : Type v) [LieRing L] [LieAlgebra R L]
local notation "C" => (canonicalChainData R L).complex

/-- The native first derived Lie ideal, viewed as its coefficient submodule. -/
abbrev derivedSubmodule : Submodule R L := LieAlgebra.derivedSeries R L 1

/-- The actual Lie algebra abelianization coefficient module. -/
abbrev Abelianization := L ⧸ derivedSubmodule R L

/-- Native brackets belong to the actual derived coefficient submodule. -/
theorem lie_mem_derivedSubmodule (x y : L) : ⁅x, y⁆ ∈ derivedSubmodule R L := by
  rw [derivedSubmodule, LieAlgebra.coe_derivedSeries_one_eq]
  exact Submodule.subset_span ⟨x, y, rfl⟩

/-- Actual native degree-one CE classes annihilate the whole derived coefficient submodule. -/
theorem derivedSubmodule_le_ker_classMap : derivedSubmodule R L ≤ (classMap R L).ker := by
  rw [derivedSubmodule, LieAlgebra.coe_derivedSeries_one_eq]
  apply Submodule.span_le.mpr
  rintro z ⟨x, y, rfl⟩
  exact classOf_lie R L x y

/-- Native degree-one classes descend through the actual Lie abelianization quotient. -/
def fromAbelianization : Abelianization R L →ₗ[R] C.homology 1 :=
  (derivedSubmodule R L).liftQ (classMap R L) (derivedSubmodule_le_ker_classMap R L)

/-- The native abelianization descent retains every actual Lie-generator class. -/
@[simp] theorem fromAbelianization_mkQ (x : L) :
    fromAbelianization R L ((derivedSubmodule R L).mkQ x) = classOf R L x :=
  LinearMap.congr_fun ((derivedSubmodule R L).liftQ_mkQ (classMap R L) _) x

private def liftedQuotientMap : L →ₗ[R] ULift.{u} (Abelianization R L) :=
  (ULift.moduleEquiv : ULift.{u} (Abelianization R L) ≃ₗ[R] Abelianization R L).symm.toLinearMap.comp
    (derivedSubmodule R L).mkQ

private theorem liftedQuotientMap_lie (x y : L) : liftedQuotientMap R L ⁅x, y⁆ = 0 := by
  have h : (derivedSubmodule R L).mkQ ⁅x, y⁆ = 0 :=
    Submodule.Quotient.eq_zero_iff_mem.mpr (lie_mem_derivedSubmodule R L x y)
  simp only [liftedQuotientMap, LinearMap.comp_apply, h, map_zero]

/-- The actual native homology descent to abelianization, preserving all coefficient universes. -/
def toAbelianization : C.homology 1 →ₗ[R] Abelianization R L :=
  (ULift.moduleEquiv : ULift.{u} (Abelianization R L) ≃ₗ[R] Abelianization R L).toLinearMap.comp
    (desc R L (ModuleCat.of R (ULift.{u} (Abelianization R L)))
      (liftedQuotientMap R L) (liftedQuotientMap_lie R L)).hom

/-- The actual first-homology descent records the native abelianization of each Lie representative. -/
@[simp] theorem toAbelianization_classOf (x : L) :
    toAbelianization R L (classOf R L x) = (derivedSubmodule R L).mkQ x := by
  simp only [toAbelianization, LinearMap.comp_apply, desc_classOf, liftedQuotientMap,
    LinearEquiv.apply_symm_apply]

/-- The native abelianization comparisons are inverse on actual first CE homology. -/
theorem fromAbelianization_toAbelianization (z : C.homology 1) :
    fromAbelianization R L (toAbelianization R L z) = z := by
  obtain ⟨x, rfl⟩ := classMap_surjective R L z
  rw [toAbelianization_classOf, fromAbelianization_mkQ]

/-- The native abelianization comparisons are inverse on the actual derived-ideal quotient. -/
theorem toAbelianization_fromAbelianization (z : Abelianization R L) :
    toAbelianization R L (fromAbelianization R L z) = z := by
  obtain ⟨x, rfl⟩ := (derivedSubmodule R L).mkQ_surjective z
  rw [fromAbelianization_mkQ, toAbelianization_classOf]

/-- Actual first CE homology is the native Lie algebra abelianization coefficient module. -/
def abelianizationEquiv : C.homology 1 ≃ₗ[R] Abelianization R L :=
  LinearEquiv.ofLinearMap (toAbelianization R L) (fromAbelianization R L)
    (by ext z; exact toAbelianization_fromAbelianization R L z)
    (by ext z; exact fromAbelianization_toAbelianization R L z)

/-- A Lie representative has zero native first CE homology class exactly when it lies in the derived ideal. -/
theorem classOf_eq_zero_iff_derived (x : L) : classOf R L x = 0 ↔ x ∈ derivedSubmodule R L := by
  rw [← (abelianizationEquiv R L).map_eq_zero_iff, toAbelianization_classOf]
  exact Submodule.Quotient.eq_zero_iff_mem

end ChevalleyEilenberg.HomologyOne
