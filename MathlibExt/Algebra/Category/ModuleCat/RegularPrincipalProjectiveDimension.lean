/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.RegularElementLeftExtCoherence
public import Mathlib.CategoryTheory.Abelian.Projective.Dimension

/-!
# Native projective dimension of regular principal quotients

The existing two regular projective terms give projective dimension at
most one over an arbitrary ring. Higher Ext therefore vanishes for every
coefficient. On the right, the quotient is projective exactly when the
scalar has a left inverse; on the left, it is projective exactly when the
scalar has a right inverse. The orientations are detected by the original
unit class and native short-exact Ext sequence.

When the appropriate inverse does not exist, the native projective
dimension is exactly one. These statements use the existing principal
presentations and native dimension APIs, not another resolution factory.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits MulOpposite

namespace ModuleCat.RegularElement

universe u v w uD vD

variable (R : Type u) [Ring R]

/-- The actual regular right presentation has native projective dimension at most one. -/
theorem quotient_hasProjectiveDimensionLE_one (a : R) (ha : IsLeftRegular a) :
    HasProjectiveDimensionLE (quotient.{u, v} R a) 1 :=
  (sequence_shortExact.{u, v} R a ha).hasProjectiveDimensionLT_X₃ 1
    inferInstance inferInstance

/-- Every native higher right Ext class vanishes over the original arbitrary ring. -/
theorem quotientExt_succ_succ_eq_zero (a : R) (ha : IsLeftRegular a)
    (M : ModuleCat.{max u v} Rᵐᵒᵖ) (n : ℕ)
    (e : Ext.{max u v} (quotient.{u, v} R a) M (n + 2)) : e = 0 := by
  letI := quotient_hasProjectiveDimensionLE_one.{u, v} R a ha
  exact e.eq_zero_of_hasProjectiveDimensionLT 2 (by omega)

/-- The original right quotient is projective exactly when the scalar has a left inverse. -/
theorem quotient_projective_iff_leftInverse (a : R) (ha : IsLeftRegular a) :
    Projective (quotient.{u, v} R a) ↔ ∃ r : R, r * a = 1 := by
  constructor
  · intro hQ
    letI := hQ
    have h := Ext.eq_zero_of_projective
      (quotientExtOneClass.{u, v} R (rightRegular.{u, v} R) a ha (ULift.up 1))
    obtain ⟨n, hn⟩ := (quotientExtOneClass_eq_zero_iff R (rightRegular.{u, v} R)
      a ha (ULift.up 1)).1 h
    refine ⟨n.down.unop, ?_⟩
    exact congrArg (fun x : rightRegular.{u, v} R => x.down.unop) hn
  · rintro ⟨r, hr⟩
    apply (projective_iff_subsingleton_ext_one (X := quotient.{u, v} R a)).2
    intro M
    apply (Ext.one_subsingleton_iff_of_projective M (sequence.{u, v} R a)
      (sequence_shortExact.{u, v} R a ha) (by infer_instance)).2
    intro e
    obtain ⟨k, rfl⟩ := (Ext.mk₀_bijective (rightRegular.{u, v} R) M).surjective e
    refine ⟨Ext.mk₀ (leftMultiplication.{u, v} R r ≫ k), ?_⟩
    change (Ext.mk₀ (leftMultiplication.{u, v} R a)).comp
      (Ext.mk₀ (leftMultiplication.{u, v} R r ≫ k)) (zero_add 0) = Ext.mk₀ k
    rw [Ext.mk₀_comp_mk₀, ← Category.assoc, leftMultiplication_comp, hr,
      leftMultiplication_one, Category.id_comp]

/-- Absence of the appropriate one-sided inverse forces native right projective dimension one. -/
theorem quotient_projectiveDimension_eq_one (a : R) (ha : IsLeftRegular a)
    (hno : ¬ ∃ r : R, r * a = 1) : projectiveDimension (quotient.{u, v} R a) = 1 := by
  apply le_antisymm
  · exact (projectiveDimension_le_iff _ 1).2
      (quotient_hasProjectiveDimensionLE_one.{u, v} R a ha)
  · apply (projectiveDimension_ge_iff _ 1).2
    intro h
    exact hno ((quotient_projective_iff_leftInverse.{u, v} R a ha).1
      (projective_iff_hasProjectiveDimensionLT_one.2 h))

/-- The actual left presentation has the same native dimension bound with right regularity. -/
theorem leftQuotient_hasProjectiveDimensionLE_one (a : R) (ha : IsRightRegular a) :
    HasProjectiveDimensionLE (leftQuotient.{u, v} R a) 1 := by
  haveI : Projective (leftRegular.{u, v} R) := by
    change Projective ((leftOppositeEquivalence.{u, v} R).functor.obj
      (rightRegular.{u, v} Rᵐᵒᵖ))
    infer_instance
  exact (leftSequence_shortExact.{u, v} R a ha).hasProjectiveDimensionLT_X₃ 1
    inferInstance inferInstance

/-- Every native higher left Ext class vanishes without a coefficient-flatness assumption. -/
theorem leftQuotientExt_succ_succ_eq_zero (a : R) (ha : IsRightRegular a)
    (M : ModuleCat.{max u v} R) (n : ℕ)
    (e : Ext.{max u v} (leftQuotient.{u, v} R a) M (n + 2)) : e = 0 := by
  letI := leftQuotient_hasProjectiveDimensionLE_one.{u, v} R a ha
  exact e.eq_zero_of_hasProjectiveDimensionLT 2 (by omega)

/-- The actual left quotient is projective exactly when the scalar has a right inverse. -/
theorem leftQuotient_projective_iff_rightInverse (a : R) (ha : IsRightRegular a) :
    Projective (leftQuotient.{u, v} R a) ↔ ∃ r : R, a * r = 1 := by
  let E := leftOppositeEquivalence.{u, v} R
  let Q := quotient.{u, v} Rᵐᵒᵖ (op a)
  constructor
  · intro hQ
    letI := hQ
    haveI : Projective (E.inverse.obj (leftQuotient.{u, v} R a)) := by infer_instance
    have hQop : Projective Q := Projective.of_iso (E.unitIso.app Q).symm inferInstance
    obtain ⟨r, hr⟩ := (quotient_projective_iff_leftInverse.{u, v} Rᵐᵒᵖ
      (op a) (isLeftRegular_op.2 ha)).1 hQop
    exact ⟨r.unop, congrArg MulOpposite.unop hr⟩
  · rintro ⟨r, hr⟩
    haveI : Projective Q := (quotient_projective_iff_leftInverse.{u, v} Rᵐᵒᵖ
      (op a) (isLeftRegular_op.2 ha)).2 ⟨op r, by apply MulOpposite.unop_injective; exact hr⟩
    change Projective (E.functor.obj Q)
    infer_instance

/-- The native left projective dimension is one when the appropriate right inverse is absent. -/
theorem leftQuotient_projectiveDimension_eq_one (a : R) (ha : IsRightRegular a)
    (hno : ¬ ∃ r : R, a * r = 1) : projectiveDimension (leftQuotient.{u, v} R a) = 1 := by
  apply le_antisymm
  · exact (projectiveDimension_le_iff _ 1).2
      (leftQuotient_hasProjectiveDimensionLE_one.{u, v} R a ha)
  · apply (projectiveDimension_ge_iff _ 1).2
    intro h
    exact hno ((leftQuotient_projective_iff_rightInverse.{u, v} R a ha).1
      (projective_iff_hasProjectiveDimensionLT_one.2 h))

/-- Any existing additive functor has no higher derived terms on the actual left quotient. -/
theorem isZero_leftQuotient_leftDerived_succ_succ
    {D : Type uD} [Category.{vD} D] [Abelian D]
    (F : ModuleCat.{max u v} R ⥤ D) [F.Additive]
    (a : R) (ha : IsRightRegular a) (n : ℕ) :
    IsZero ((F.leftDerived (n + 2)).obj (leftQuotient.{u, v} R a)) := by
  haveI : Projective (leftRegular.{u, v} R) := by
    change Projective ((leftOppositeEquivalence.{u, v} R).functor.obj
      (rightRegular.{u, v} Rᵐᵒᵖ))
    infer_instance
  exact CategoryTheory.LeftDerivedDelta.isZero_leftDerived_projectivePresentation_succ_succ
    F (leftSequence.{u, v} R a) (leftSequence_shortExact R a ha) n

end ModuleCat.RegularElement
