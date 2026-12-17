/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.PrincipalTorPresentationMap
public import MathlibExt.CategoryTheory.Abelian.LeftDerived.Additive
public import Mathlib.CategoryTheory.Conj

/-!
# Quotient endomorphisms acting on principal Tor

The actual endomorphism ring of a regular principal right quotient acts
on its first derived tensor group. Transport by the original
connecting-normalized annihilator isomorphism gives a ring homomorphism
to endomorphisms of the additive scalar annihilator. The construction
uses native `Functor.mapEnd` and `Iso.conj`.

Every actual quotient endomorphism is admitted; no presentation lift is
chosen. For an explicit square `s * a = a * r`, the resulting action is
the original coefficient action by `r`. Linear coefficient maps commute
with the action, including noninvertible maps. The annihilator is not
asserted to be a module over the original noncommutative ring.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace ModuleCat.RegularElement

universe u v w t

variable (R : Type u) [Ring R] (N : ModuleCat.{max u v} R)

/-- Native endomorphism transport through the actual principal Tor computation. -/
def principalTorEndRingHom (a : R) (ha : IsLeftRegular a) :
    End (quotient.{u, v} R a) →+* End (annihilatorGroup R a N) where
  toMonoidHom := (principalRightTorOneIso.{u, v} R N a ha).conj.toMonoidHom.comp
    (((rightTensorGroup.{u, v} R N).leftDerived 1).mapEnd (quotient.{u, v} R a))
  map_zero' := by
    apply End.ext
    change (principalRightTorOneIso.{u, v} R N a ha).inv ≫
        ((rightTensorGroup.{u, v} R N).leftDerived 1).map (0 : quotient R a ⟶ quotient R a) ≫
          (principalRightTorOneIso.{u, v} R N a ha).hom = 0
    rw [Functor.map_zero, zero_comp, comp_zero]
  map_add' φ ψ := by
    apply End.ext
    change (principalRightTorOneIso.{u, v} R N a ha).inv ≫
        ((rightTensorGroup.{u, v} R N).leftDerived 1).map (φ.asHom + ψ.asHom) ≫
          (principalRightTorOneIso.{u, v} R N a ha).hom =
      ((principalRightTorOneIso.{u, v} R N a ha).inv ≫
        ((rightTensorGroup.{u, v} R N).leftDerived 1).map φ.asHom ≫
          (principalRightTorOneIso.{u, v} R N a ha).hom) +
      ((principalRightTorOneIso.{u, v} R N a ha).inv ≫
        ((rightTensorGroup.{u, v} R N).leftDerived 1).map ψ.asHom ≫
          (principalRightTorOneIso.{u, v} R N a ha).hom)
    rw [Functor.map_add, Preadditive.add_comp, Preadditive.comp_add]

/-- The action is the original first-derived map, conjugated by its canonical reader. -/
theorem principalTorEndRingHom_asHom (a : R) (ha : IsLeftRegular a)
    (φ : End (quotient.{u, v} R a)) :
    (principalTorEndRingHom.{u, v} R N a ha φ).asHom =
      (principalRightTorOneIso.{u, v} R N a ha).inv ≫
        ((rightTensorGroup.{u, v} R N).leftDerived 1).map φ.asHom ≫
          (principalRightTorOneIso.{u, v} R N a ha).hom := rfl

/-- The actual Tor reader intertwines every quotient endomorphism. -/
@[reassoc]
theorem principalTorEndRingHom_unit (a : R) (ha : IsLeftRegular a)
    (φ : End (quotient.{u, v} R a)) :
    (principalRightTorOneIso.{u, v} R N a ha).hom ≫
        (principalTorEndRingHom.{u, v} R N a ha φ).asHom =
      ((rightTensorGroup.{u, v} R N).leftDerived 1).map φ.asHom ≫
        (principalRightTorOneIso.{u, v} R N a ha).hom := by
  rw [principalTorEndRingHom_asHom, Iso.hom_inv_id_assoc]

/-- An explicit presentation endomorphism acts by its degree-one scalar. -/
theorem principalTorEndRingHom_presentation (a r s : R) (ha : IsLeftRegular a)
    (h : s * a = a * r) :
    (principalTorEndRingHom.{u, v} R N a ha
      (End.of (principalQuotientMap.{u, v} R a a r s h))).asHom =
        principalAnnihilatorPresentationMap R N a a r s h := by
  rw [principalTorEndRingHom_asHom]
  change (principalRightTorOneIso.{u, v} R N a ha).inv ≫
      principalRightTorPresentationMap.{u, v} R N a a r s h ≫
        (principalRightTorOneIso.{u, v} R N a ha).hom = _
  rw [principalRightTorPresentationMap_annihilator, Iso.inv_hom_id_assoc]

/-- The original annihilated coefficient is retained by the explicit endomorphism reader. -/
theorem principalTorEndRingHom_presentation_apply (a r s : R) (ha : IsLeftRegular a)
    (h : s * a = a * r) (n : annihilatorGroup R a N) :
    ((principalTorEndRingHom.{u, v} R N a ha
        (End.of (principalQuotientMap.{u, v} R a a r s h))).asHom n).val = r • n.val := by
  rw [principalTorEndRingHom_presentation]
  rfl

/-- Multiplication of actual quotient endomorphisms has the native function-composition order. -/
theorem principalTorEndRingHom_mul_apply (a : R) (ha : IsLeftRegular a)
    (φ ψ : End (quotient.{u, v} R a)) (n : annihilatorGroup R a N) :
    (principalTorEndRingHom.{u, v} R N a ha (φ * ψ)).asHom n =
      (principalTorEndRingHom.{u, v} R N a ha φ).asHom
        ((principalTorEndRingHom.{u, v} R N a ha ψ).asHom n) := by
  rw [map_mul]
  rfl

/-- Linear coefficient maps commute with the action of every actual quotient endomorphism. -/
@[reassoc]
theorem principalTorEndRingHom_coefficient (a : R) (ha : IsLeftRegular a)
    {N' : ModuleCat.{max u v} R} (g : N ⟶ N') (φ : End (quotient.{u, v} R a)) :
    (principalTorEndRingHom.{u, v} R N a ha φ).asHom ≫ annihilatorMap R a g =
      annihilatorMap R a g ≫ (principalTorEndRingHom.{u, v} R N' a ha φ).asHom := by
  let α : rightTensorGroup.{u, v} R N ⟶ rightTensorGroup.{u, v} R N' :=
    (ModuleCat.BalancedTensor.groupBifunctor R).flip.map g
  apply (cancel_epi (principalRightTorOneIso.{u, v} R N a ha).hom).1
  simp only [Category.assoc, principalTorEndRingHom_unit_assoc]
  rw [← principalRightTorOneIso_coefficient, ← principalRightTorOneIso_coefficient_assoc,
    principalTorEndRingHom_unit]
  simpa only [Category.assoc] using
    congrArg (fun f => f ≫ (principalRightTorOneIso.{u, v} R N' a ha).hom)
      ((NatTrans.leftDerived α 1).naturality φ.asHom)

/-- The ring-map action kernel consists of the actual endomorphisms killed by first derivation. -/
theorem principalTorEndRingHom_eq_zero_iff (a : R) (ha : IsLeftRegular a)
    (φ : End (quotient.{u, v} R a)) :
    principalTorEndRingHom.{u, v} R N a ha φ = 0 ↔
      ((rightTensorGroup.{u, v} R N).leftDerived 1).map φ.asHom = 0 := by
  constructor
  · intro h
    apply (cancel_mono (principalRightTorOneIso.{u, v} R N a ha).hom).1
    rw [← principalTorEndRingHom_unit, h]
    change (principalRightTorOneIso.{u, v} R N a ha).hom ≫
        (0 : annihilatorGroup R a N ⟶ annihilatorGroup R a N) =
      (0 : ((rightTensorGroup.{u, v} R N).leftDerived 1).obj (quotient R a) ⟶ _) ≫
        (principalRightTorOneIso.{u, v} R N a ha).hom
    rw [comp_zero, zero_comp]
  · intro h
    apply End.ext
    rw [principalTorEndRingHom_asHom, h]
    change (principalRightTorOneIso.{u, v} R N a ha).inv ≫
        (0 : ((rightTensorGroup.{u, v} R N).leftDerived 1).obj (quotient R a) ⟶ _) ≫
          (principalRightTorOneIso.{u, v} R N a ha).hom = 0
    rw [zero_comp, comp_zero]

/-- The same action after the native common lift of an original coefficient module. -/
abbrev principalTorEndRingHomAt (a : R) (ha : IsLeftRegular a) (M : ModuleCat.{w} R) :
    let L := ModuleCat.uliftFunctor.{max u w t, w} R
    End (quotient.{u, max w t} R a) →+* End (annihilatorGroup R a (L.obj M)) :=
  principalTorEndRingHom.{u, max w t} R
    ((ModuleCat.uliftFunctor.{max u w t, w} R).obj M) a ha

end ModuleCat.RegularElement
