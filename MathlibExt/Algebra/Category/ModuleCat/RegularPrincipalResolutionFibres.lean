/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.RegularPrincipalExtResolution

/-!
# Original coefficient fibres in arbitrary principal Ext models

Native resolution classes are additive in their original coefficient.
Their equality is exactly equality modulo the scalar-action image,
independently of the supplied resolution. Every actual compatible
identity comparison is an earned isomorphism of these models.
The right image is `n*a`; the left image is `a*n`.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open CochainComplex.HomComplex

namespace ModuleCat.RegularElement

universe u v

variable (R : Type u) [Ring R] (M : ModuleCat.{max u v} Rᵐᵒᵖ)

/-- The native right regular Hom reader is additive on original coefficient differences. -/
theorem regularHomFrom_sub (m n : M) :
    regularHomFrom R M (m - n) = regularHomFrom R M m - regularHomFrom R M n :=
  (regularHomEquiv R M).symm.map_sub m n

/-- The positive original right Yoneda class is additive on coefficient differences. -/
theorem quotientExtOneClass_sub (a : R) (ha : IsLeftRegular a) (m n : M) :
    quotientExtOneClass R M a ha (m - n) =
      quotientExtOneClass R M a ha m - quotientExtOneClass R M a ha n := by
  simp only [quotientExtOneClass, regularHomFrom_sub, sub_eq_add_neg, Ext.mk₀_add,
    Ext.mk₀_neg, Ext.comp_add, Ext.comp_neg]

/-- Every supplied native resolution retains the same original coefficient difference. -/
theorem rightExtResolutionClass_sub (a : R) (ha : IsLeftRegular a)
    (P : ProjectiveResolution (quotient.{u, v} R a)) (m n : M) :
    rightExtResolutionClass R M a ha P (m - n) =
      rightExtResolutionClass R M a ha P m - rightExtResolutionClass R M a ha P n := by
  rw [rightExtResolutionClass, quotientExtOneClass_sub,
    ProjectiveResolution.extEquivCohomologyClass_sub]

/-- Vanishing in the actual model is precisely the original right scalar-action image. -/
theorem rightExtResolutionClass_eq_zero_iff (a : R) (ha : IsLeftRegular a)
    (P : ProjectiveResolution (quotient.{u, v} R a)) (m : M) :
    rightExtResolutionClass R M a ha P m = 0 ↔
      ∃ n : M, coefficientRightAction R a M n = m := by
  change P.extAddEquivCohomologyClass (quotientExtOneClass R M a ha m) = 0 ↔ _
  rw [P.extAddEquivCohomologyClass.map_eq_zero_iff, quotientExtOneClass_eq_zero_iff]

/-- Coefficient fibres in any supplied model are exactly the original scalar quotient fibres. -/
theorem rightExtResolutionClass_eq_iff (a : R) (ha : IsLeftRegular a)
    (P : ProjectiveResolution (quotient.{u, v} R a)) (m n : M) :
    rightExtResolutionClass R M a ha P m = rightExtResolutionClass R M a ha P n ↔
      ∃ t : M, coefficientRightAction R a M t = m - n := by
  rw [← sub_eq_zero, ← rightExtResolutionClass_sub,
    rightExtResolutionClass_eq_zero_iff R M a ha P (m - n)]

/-- Every actual compatible identity lift gives an isomorphism of the supplied Ext models. -/
theorem rightExtResolutionMap_identity_isIso (a : R) (ha : IsLeftRegular a)
    (P Q : ProjectiveResolution (quotient.{u, v} R a))
    (φ : ProjectiveResolution.Hom P Q (𝟙 _)) : IsIso (rightExtResolutionMap R M P Q φ) := by
  have he : rightExtResolutionMap R M P Q φ =
      (rightExtResolutionOneIso R M a ha Q).hom ≫ (rightExtResolutionOneIso R M a ha P).inv := by
    apply AddCommGrpCat.ext
    intro x
    obtain ⟨e, rfl⟩ := Q.extEquivCohomologyClass.surjective x
    change CohomologyClass.precompMap φ.hom' (Q.extEquivCohomologyClass e) =
      P.extEquivCohomologyClass ((quotientExtOneIso R M a ha).inv
        ((quotientExtOneIso R M a ha).hom e))
    rw [ProjectiveResolution.extEquivCohomologyClass_precomp φ, Ext.mk₀_id_comp]
    rw [ConcreteCategory.congr_hom (quotientExtOneIso R M a ha).hom_inv_id e]
  rw [he]
  infer_instance

section Left

variable (N : ModuleCat.{max u v} R)

/-- The actual left regular Hom map retains original coefficient differences. -/
theorem leftRegularHomFrom_sub (m n : N) :
    leftRegularHomFrom R N (m - n) = leftRegularHomFrom R N m - leftRegularHomFrom R N n := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change x.down.unop.unop • (m - n) = x.down.unop.unop • m - x.down.unop.unop • n
  exact smul_sub _ _ _

/-- The actual positive left connecting class preserves the original coefficient difference. -/
theorem leftQuotientExtOneClass_sub (a : R) (ha : IsRightRegular a) (m n : N) :
    leftQuotientExtOneClass R N a ha (m - n) =
      leftQuotientExtOneClass R N a ha m - leftQuotientExtOneClass R N a ha n := by
  simp only [leftQuotientExtOneClass, leftRegularHomFrom_sub, sub_eq_add_neg,
    Ext.mk₀_add, Ext.mk₀_neg, Ext.comp_add, Ext.comp_neg]

/-- The supplied native left resolution retains the original coefficient difference. -/
theorem leftExtResolutionClass_sub (a : R) (ha : IsRightRegular a)
    (P : ProjectiveResolution (leftQuotient.{u, v} R a)) (m n : N) :
    leftExtResolutionClass R N a ha P (m - n) =
      leftExtResolutionClass R N a ha P m - leftExtResolutionClass R N a ha P n := by
  rw [leftExtResolutionClass, leftQuotientExtOneClass_sub,
    ProjectiveResolution.extEquivCohomologyClass_sub]

/-- Vanishing in any supplied left resolution model is exactly the original scalar image. -/
theorem leftExtResolutionClass_eq_zero_iff (a : R) (ha : IsRightRegular a)
    (P : ProjectiveResolution (leftQuotient.{u, v} R a)) (m : N) :
    leftExtResolutionClass R N a ha P m = 0 ↔ ∃ n : N, a • n = m := by
  change P.extAddEquivCohomologyClass (leftQuotientExtOneClass R N a ha m) = 0 ↔ _
  rw [P.extAddEquivCohomologyClass.map_eq_zero_iff, leftQuotientExtOneClass_eq_zero_iff]

/-- Equality of actual left model classes is equality modulo the original left scalar image. -/
theorem leftExtResolutionClass_eq_iff (a : R) (ha : IsRightRegular a)
    (P : ProjectiveResolution (leftQuotient.{u, v} R a)) (m n : N) :
    leftExtResolutionClass R N a ha P m = leftExtResolutionClass R N a ha P n ↔
      ∃ t : N, a • t = m - n := by
  rw [← sub_eq_zero, ← leftExtResolutionClass_sub,
    leftExtResolutionClass_eq_zero_iff R N a ha P (m - n)]

end Left

end ModuleCat.RegularElement
