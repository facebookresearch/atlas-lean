/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.PrincipalPresentationMorphisms
public import MathlibExt.CategoryTheory.Abelian.LeftDerived.Additive

/-!
# Additive combinations of actual principal presentation maps

For fixed source and target scalars, presentation squares may be added,
negated and summed over a finite set. Their actual native quotient maps
are the corresponding additive combinations. Applying the existing
first-derived tensor functor retains these same maps and coefficients.

The laws hold over arbitrary rings. They require no centrality, scalar
regularity or coefficient flatness to construct the quotient maps.
Regularity is used only for the original annihilator reader.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace ModuleCat.RegularElement

universe u v w

variable (R : Type u) [Ring R]

@[simp]
theorem leftMultiplication_zero : leftMultiplication.{u, v} R 0 = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply ULift.ext
  apply MulOpposite.unop_injective
  change 0 * x.down.unop = 0
  exact zero_mul _

@[simp]
theorem leftMultiplication_neg (r : R) :
    leftMultiplication.{u, v} R (-r) = -leftMultiplication.{u, v} R r := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply ULift.ext
  apply MulOpposite.unop_injective
  change (-r) * x.down.unop = -(r * x.down.unop)
  exact neg_mul _ _

theorem principalPresentation_add_condition (a b r s r' s' : R)
    (h : s * a = b * r) (h' : s' * a = b * r') :
    (s + s') * a = b * (r + r') := by
  rw [add_mul, h, h', mul_add]

theorem principalPresentation_neg_condition (a b r s : R) (h : s * a = b * r) :
    (-s) * a = b * (-r) := by
  rw [neg_mul, h, mul_neg]

/-- Adding the two actual squares adds their native quotient maps. -/
theorem principalQuotientMap_add (a b r s r' s' : R)
    (h : s * a = b * r) (h' : s' * a = b * r') :
    principalQuotientMap.{u, v} R a b (r + r') (s + s')
        (principalPresentation_add_condition R a b r s r' s' h h') =
      principalQuotientMap.{u, v} R a b r s h + principalQuotientMap R a b r' s' h' := by
  apply (cancel_epi (cokernel.π (leftMultiplication.{u, v} R a))).1
  simp only [Preadditive.comp_add, principalQuotientMap_π, leftMultiplication_add,
    Preadditive.add_comp]

@[simp]
theorem principalQuotientMap_zero (a b : R) :
    principalQuotientMap.{u, v} R a b 0 0 (by simp) = 0 := by
  apply (cancel_epi (cokernel.π (leftMultiplication.{u, v} R a))).1
  simp only [principalQuotientMap_π, leftMultiplication_zero, zero_comp, comp_zero]

theorem principalQuotientMap_neg (a b r s : R) (h : s * a = b * r) :
    principalQuotientMap.{u, v} R a b (-r) (-s)
        (principalPresentation_neg_condition R a b r s h) =
      -principalQuotientMap.{u, v} R a b r s h := by
  apply (cancel_epi (cokernel.π (leftMultiplication.{u, v} R a))).1
  simp only [principalQuotientMap_π, leftMultiplication_neg,
    Preadditive.neg_comp, Preadditive.comp_neg]

/-- Finite sums of actual regular-term maps retain their original scalar sum. -/
theorem leftMultiplication_sum {ι : Type w} (I : Finset ι) (r : ι → R) :
    leftMultiplication.{u, v} R (∑ i ∈ I, r i) = ∑ i ∈ I, leftMultiplication.{u, v} R (r i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, leftMultiplication_zero]
  | @insert i I hi ih =>
      rw [Finset.sum_insert hi, leftMultiplication_add, ih, Finset.sum_insert hi]

theorem principalPresentation_sum_condition {ι : Type w} (I : Finset ι) (a b : R)
    (r s : ι → R) (h : ∀ i, s i * a = b * r i) :
    (∑ i ∈ I, s i) * a = b * (∑ i ∈ I, r i) := by
  rw [Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => h i)

/-- The original quotient projection reads a finite sum of actual presentation squares. -/
theorem principalQuotientMap_sum {ι : Type w} (I : Finset ι) (a b : R)
    (r s : ι → R) (h : ∀ i, s i * a = b * r i) :
    principalQuotientMap.{u, v} R a b (∑ i ∈ I, r i) (∑ i ∈ I, s i)
        (principalPresentation_sum_condition R I a b r s h) =
      ∑ i ∈ I, principalQuotientMap.{u, v} R a b (r i) (s i) (h i) := by
  apply (cancel_epi (cokernel.π (leftMultiplication.{u, v} R a))).1
  simp only [principalQuotientMap_π, leftMultiplication_sum,
    Preadditive.sum_comp, Preadditive.comp_sum]

variable (N : ModuleCat.{max u v} R)

/-- First derivation preserves the same finite combination of original quotient maps. -/
theorem principalRightTorPresentationMap_sum {ι : Type w} (I : Finset ι) (a b : R)
    (r s : ι → R) (h : ∀ i, s i * a = b * r i) :
    principalRightTorPresentationMap.{u, v} R N a b (∑ i ∈ I, r i) (∑ i ∈ I, s i)
        (principalPresentation_sum_condition R I a b r s h) =
      ∑ i ∈ I, principalRightTorPresentationMap.{u, v} R N a b (r i) (s i) (h i) := by
  change ((rightTensorGroup.{u, v} R N).leftDerived 1).map _ = _
  rw [principalQuotientMap_sum]
  exact Functor.map_sum _ _ _

/-- The finite combination retains its original degree-one coefficient action. -/
theorem principalRightTorPresentationMap_sum_read {ι : Type w} (I : Finset ι) (a b : R)
    (r s : ι → R) (h : ∀ i, s i * a = b * r i)
    (ha : IsLeftRegular a) (hb : IsLeftRegular b)
    (x : ((rightTensorGroup.{u, v} R N).leftDerived 1).obj (quotient.{u, v} R a)) :
    ((principalRightTorOneIso.{u, v} R N b hb).hom.hom
      ((∑ i ∈ I, principalRightTorPresentationMap.{u, v} R N a b (r i) (s i) (h i)) x)).val =
      (∑ i ∈ I, r i) • ((principalRightTorOneIso.{u, v} R N a ha).hom.hom x).val := by
  rw [← principalRightTorPresentationMap_sum]
  exact principalRightTorPresentationMap_read.{u, v} R N a b _ _
    (principalPresentation_sum_condition R I a b r s h) ha hb x

end ModuleCat.RegularElement
