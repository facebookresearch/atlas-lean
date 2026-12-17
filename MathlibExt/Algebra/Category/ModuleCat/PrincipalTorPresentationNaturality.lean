/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.PrincipalPresentationMorphisms
public import MathlibExt.Algebra.Category.ModuleCat.PrincipalTorPresentationMap
public import Mathlib.CategoryTheory.Functor.EpiMono

/-!
# The first derived map of a principal presentation

For `s * a = b * r`, the actual quotient map induces multiplication by
`r` on additive annihilators. The proof uses the original short-exact
connecting map and the regular tensor unit. It does not identify the
degree-one action with the degree-zero scalar `s`.

These maps compose with the ordered products `(t * r, u * s)` and commute
with arbitrary linear coefficient maps. The annihilators remain additive
groups over a noncommutative ring; no scalar is required to be central.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.LeftDerivedDelta

namespace ModuleCat.RegularElement

universe u v w

variable (R : Type u) [Ring R]

section Annihilator

variable (N : ModuleCat.{w} R)

/-- The degree-one scalar acts on the actual additive scalar annihilator. -/
abbrev annihilatorPresentationMap (a b r s : R) (h : s * a = b * r) :
    annihilatorGroup R a N ⟶ annihilatorGroup R b N :=
  principalAnnihilatorPresentationMap R N a b r s h

@[simp]
theorem annihilatorPresentationMap_apply (a b r s : R) (h : s * a = b * r)
    (x : annihilatorGroup R a N) :
    (annihilatorPresentationMap R N a b r s h x).val = r • x.val := rfl

@[simp]
theorem annihilatorPresentationMap_id (a : R) :
    annihilatorPresentationMap R N a a 1 1 (by simp) = 𝟙 (annihilatorGroup R a N) := by
  simpa only [annihilatorPresentationMap] using
    principalAnnihilatorPresentationMap_id R N a

@[reassoc]
theorem annihilatorPresentationMap_comp (a b c r s t u' : R)
    (h : s * a = b * r) (h' : u' * b = c * t) :
    annihilatorPresentationMap R N a b r s h ≫ annihilatorPresentationMap R N b c t u' h' =
      annihilatorPresentationMap R N a c (t * r) (u' * s)
        (principalPresentationRelation_comp R h h') := by
  simpa only [annihilatorPresentationMap] using
    principalAnnihilatorPresentationMap_comp R N a b c r s t u' h h'

/-- A linear coefficient map preserves the same degree-one scalar action. -/
@[reassoc]
theorem annihilatorPresentationMap_coefficient (a b r s : R) (h : s * a = b * r)
    {N' : ModuleCat.{w} R} (g : N ⟶ N') :
    annihilatorPresentationMap R N a b r s h ≫ annihilatorMap R b g =
      annihilatorMap R a g ≫ annihilatorPresentationMap R N' a b r s h := by
  simpa only [annihilatorPresentationMap] using
    (principalAnnihilatorPresentationMap_coefficient R N a b r s h g).symm

/-- A zero degree-one parameter gives a zero map, regardless of the middle parameter. -/
theorem annihilatorPresentationMap_zero (a b s : R) (h : s * a = b * 0) :
    annihilatorPresentationMap R N a b 0 s h = 0 := by
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro x
  apply Subtype.ext
  exact zero_smul R x.val

/-- Changing a degree-one lift by `c * a` has no effect on the actual annihilator. -/
theorem annihilatorPresentationMap_change_lift (a b r s r' s' c : R)
    (h : s * a = b * r) (h' : s' * a = b * r') (hr : r' = r + c * a) :
    annihilatorPresentationMap R N a b r' s' h' =
      annihilatorPresentationMap R N a b r s h := by
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro x
  apply Subtype.ext
  change r' • x.val = r • x.val
  rw [hr, add_smul, mul_smul, x.property, smul_zero, add_zero]

end Annihilator

section Derived

variable (N : ModuleCat.{max u v} R)

@[reassoc (attr := simp)]
theorem annihilatorPresentationMap_inclusion (a b r s : R) (h : s * a = b * r) :
    annihilatorPresentationMap R N a b r s h ≫ annihilatorInclusion R N b =
      annihilatorInclusion R N a ≫ AddCommGrpCat.ofHom (coefficientAction R r N) :=
  principalAnnihilatorPresentationMap_inclusion R N a b r s h

/-- The quotient map reads as `r` through the actual native connecting-normalized Iso. -/
@[reassoc]
theorem principalRightTorOneIso_presentation (a b r s : R)
    (ha : IsLeftRegular a) (hb : IsLeftRegular b) (h : s * a = b * r) :
    ((rightTensorGroup.{u, v} R N).leftDerived 1).map
        (principalQuotientMap.{u, v} R a b r s h) ≫
          (principalRightTorOneIso.{u, v} R N b hb).hom =
      (principalRightTorOneIso.{u, v} R N a ha).hom ≫
        annihilatorPresentationMap R N a b r s h := by
  simpa only [annihilatorPresentationMap, principalRightTorPresentationMap] using
    principalRightTorPresentationMap_annihilator.{u, v} R N a b r s h ha hb

/-- An original annihilated coefficient maps to the class of `r • n`. -/
theorem principalRightTorOneClass_presentation (a b r s : R)
    (ha : IsLeftRegular a) (hb : IsLeftRegular b) (h : s * a = b * r)
    (n : N) (hn : a • n = 0) :
    ((rightTensorGroup.{u, v} R N).leftDerived 1).map
        (principalQuotientMap.{u, v} R a b r s h)
        (principalRightTorOneClass R N a ha n hn) =
      principalRightTorOneClass R N b hb (r • n)
        (by rw [← mul_smul, ← h, mul_smul, hn, smul_zero]) := by
  simpa only [principalRightTorPresentationMap] using
    principalRightTorPresentationMap_class.{u, v} R N a b r s h ha hb n hn

/-- A zero middle action gives a zero actual tensor map by the original quotient projection. -/
theorem principalRightTensorPresentationMap_zero (a b r s : R) (h : s * a = b * r)
    (hs : ∀ n : N, s • n = 0) :
    (rightTensorGroup.{u, v} R N).map (principalQuotientMap R a b r s h) = 0 := by
  let F := rightTensorGroup.{u, v} R N
  have hc : AddCommGrpCat.ofHom (coefficientAction R s N) = 0 := by
    ext n
    exact hs n
  have hm : F.map (leftMultiplication.{u, v} R s) = 0 := by
    apply (cancel_mono (regularRightTensorUnitIso.{u, v} R N).hom).1
    rw [regularRightTensorUnitIso_leftMultiplication, hc, comp_zero, zero_comp]
  apply (cancel_epi (F.map (cokernel.π (leftMultiplication.{u, v} R a)))).1
  rw [← F.map_comp, principalQuotientMap_π, F.map_comp, hm, zero_comp, comp_zero]

end Derived

end ModuleCat.RegularElement
