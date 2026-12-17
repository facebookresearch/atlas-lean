/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.RegularPrincipalPresentationMorphism

/-!
# Compatibility laws for canonical principal presentations

The public principal presentation maps have the original degree-one
parameter `r`, middle parameter `s`, and relation `s * a = b * r`.
Their identity and ordered composition laws are inherited. The sequence
reader below is a thin specialization of that canonical morphism.

Changing the middle lift by a map through the target differential does
not change the actual native quotient map. No commutativity or scalar
regularity is needed for this lift-independence statement.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace ModuleCat.RegularElement

universe u v

variable (R : Type u) [Ring R]

@[simp]
theorem leftMultiplication_add (r s : R) :
    leftMultiplication.{u, v} R (r + s) =
      leftMultiplication.{u, v} R r + leftMultiplication.{u, v} R s := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply ULift.ext
  apply MulOpposite.unop_injective
  change (r + s) * x.down.unop = r * x.down.unop + s * x.down.unop
  exact add_mul _ _ _

/-- The scalar relation is the actual square of the two regular differentials. -/
theorem principalPresentationSquare (a b r s : R) (h : s * a = b * r) :
    leftMultiplication.{u, v} R r ≫ leftMultiplication.{u, v} R b =
      leftMultiplication.{u, v} R a ≫ leftMultiplication.{u, v} R s :=
  (principalPresentation_square.{u, v} R a b r s h).symm

/-- Its value on an original regular representative is the degree-zero scalar `s`. -/
theorem principalQuotientMap_representative (a b r s : R) (h : s * a = b * r)
    (x : rightRegular.{u, v} R) :
    principalQuotientMap R a b r s h (cokernel.π (leftMultiplication R a) x) =
      cokernel.π (leftMultiplication R b) (leftMultiplication R s x) := by
  exact ConcreteCategory.congr_hom (principalQuotientMap_π.{u, v} R a b r s h) x

/-- All three maps belong to the original short complexes. -/
abbrev principalSequenceMap (a b r s : R) (h : s * a = b * r) :
    sequence.{u, v} R a ⟶ sequence.{u, v} R b :=
  principalPresentationMorphism.{u, v} R a b r s h

@[simp]
theorem principalSequenceMap_τ₁ (a b r s : R) (h : s * a = b * r) :
    (principalSequenceMap.{u, v} R a b r s h).τ₁ = leftMultiplication.{u, v} R r :=
  principalPresentationMorphism_τ₁.{u, v} R a b r s h

@[simp]
theorem principalSequenceMap_τ₂ (a b r s : R) (h : s * a = b * r) :
    (principalSequenceMap.{u, v} R a b r s h).τ₂ = leftMultiplication.{u, v} R s :=
  principalPresentationMorphism_τ₂.{u, v} R a b r s h

@[simp]
theorem principalSequenceMap_τ₃ (a b r s : R) (h : s * a = b * r) :
    (principalSequenceMap.{u, v} R a b r s h).τ₃ = principalQuotientMap.{u, v} R a b r s h :=
  principalPresentationMorphism_τ₃.{u, v} R a b r s h

theorem principalPresentationRelation_comp {a b c r s t u' : R}
    (h : s * a = b * r) (h' : u' * b = c * t) : (u' * s) * a = c * (t * r) :=
  principalPresentation_comp_condition R a b c r s t u' h h'

/-- A change of the middle lift through the target differential preserves the quotient map. -/
theorem principalQuotientMap_change_lift (a b r s r' s' c : R)
    (h : s * a = b * r) (h' : s' * a = b * r') (hs : s' = s + b * c) :
    principalQuotientMap.{u, v} R a b r' s' h' = principalQuotientMap R a b r s h := by
  apply (cancel_epi (cokernel.π (leftMultiplication.{u, v} R a))).1
  rw [principalQuotientMap_π, principalQuotientMap_π, hs, leftMultiplication_add,
    Preadditive.add_comp]
  rw [← leftMultiplication_comp R c b, Category.assoc, cokernel.condition,
    comp_zero, add_zero]

@[simp]
theorem principalSequenceMap_id (a : R) :
    principalSequenceMap.{u, v} R a a 1 1 (by simp) = 𝟙 (sequence.{u, v} R a) := by
  simpa only [principalSequenceMap] using principalPresentationMorphism_id.{u, v} R a

@[reassoc]
theorem principalSequenceMap_comp (a b c r s t u' : R)
    (h : s * a = b * r) (h' : u' * b = c * t) :
    principalSequenceMap.{u, v} R a b r s h ≫ principalSequenceMap.{u, v} R b c t u' h' =
      principalSequenceMap.{u, v} R a c (t * r) (u' * s)
        (principalPresentationRelation_comp R h h') := by
  simpa only [principalSequenceMap] using
    principalPresentationMorphism_comp.{u, v} R a b c r s t u' h h'

end ModuleCat.RegularElement
