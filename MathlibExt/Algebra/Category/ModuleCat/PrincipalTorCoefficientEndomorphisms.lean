/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.PrincipalTorEndomorphisms

/-!
# The commuting coefficient endomorphism action

Every actual linear endomorphism of the coefficient module preserves its
additive scalar annihilator. These restrictions form a ring homomorphism.
For a regular principal quotient, the same homomorphism reads the native
first-derived coefficient transformations.

The coefficient action commutes with the action of the actual quotient
endomorphism ring. No scalar action on the annihilator is asserted to be
linear over the original ring, and no general centralizer construction is
introduced. The kernel is characterized on original annihilated elements.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace ModuleCat.RegularElement

universe u v

variable (R : Type u) [Ring R] (N : ModuleCat.{max u v} R)

/-- Restrict actual linear coefficient endomorphisms to the original additive annihilator. -/
def principalAnnihilatorCoefficientEndRingHom (a : R) :
    End N →+* End (annihilatorGroup R a N) where
  toFun ψ := End.of (annihilatorMap R a ψ.asHom)
  map_one' := by
    apply End.ext
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro n
    apply Subtype.ext
    rfl
  map_mul' ψ χ := by
    apply End.ext
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro n
    apply Subtype.ext
    rfl
  map_zero' := by
    apply End.ext
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro n
    apply Subtype.ext
    rfl
  map_add' ψ χ := by
    apply End.ext
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro n
    apply Subtype.ext
    rfl

theorem principalAnnihilatorCoefficientEndRingHom_asHom (a : R) (ψ : End N) :
    (principalAnnihilatorCoefficientEndRingHom R N a ψ).asHom = annihilatorMap R a ψ.asHom :=
  rfl

/-- The native first-derived coefficient map has this exact original-annihilator reader. -/
@[reassoc]
theorem principalAnnihilatorCoefficientEndRingHom_unit (a : R) (ha : IsLeftRegular a)
    (ψ : End N) :
    (principalRightTorOneIso.{u, v} R N a ha).hom ≫
        (principalAnnihilatorCoefficientEndRingHom R N a ψ).asHom =
      (NatTrans.leftDerived ((ModuleCat.BalancedTensor.groupBifunctor R).flip.map ψ.asHom) 1).app
        (quotient.{u, v} R a) ≫ (principalRightTorOneIso.{u, v} R N a ha).hom :=
  (principalRightTorOneIso_coefficient.{u, v} R N a ha ψ.asHom).symm

/-- An original coefficient square transports the actual restricted action. -/
@[reassoc]
theorem principalAnnihilatorCoefficientEndRingHom_naturality (a : R)
    {N' : ModuleCat.{max u v} R} (g : N ⟶ N') (ψ : End N) (χ : End N')
    (h : g ≫ χ.asHom = ψ.asHom ≫ g) :
    annihilatorMap R a g ≫ (principalAnnihilatorCoefficientEndRingHom R N' a χ).asHom =
      (principalAnnihilatorCoefficientEndRingHom R N a ψ).asHom ≫ annihilatorMap R a g := by
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro n
  apply Subtype.ext
  exact ConcreteCategory.congr_hom h n.val

/-- The two actual endomorphism actions commute on the same original annihilator. -/
@[reassoc]
theorem principalTorEndRingHom_comm_coefficient (a : R) (ha : IsLeftRegular a)
    (φ : End (quotient.{u, v} R a)) (ψ : End N) :
    (principalTorEndRingHom.{u, v} R N a ha φ).asHom ≫
        (principalAnnihilatorCoefficientEndRingHom R N a ψ).asHom =
      (principalAnnihilatorCoefficientEndRingHom R N a ψ).asHom ≫
        (principalTorEndRingHom.{u, v} R N a ha φ).asHom := by
  simp only [principalAnnihilatorCoefficientEndRingHom_asHom]
  exact principalTorEndRingHom_coefficient.{u, v} R N a ha ψ.asHom φ

/-- The coefficient action kernel is tested on actual annihilated coefficients. -/
theorem principalAnnihilatorCoefficientEndRingHom_eq_zero_iff (a : R) (ψ : End N) :
    principalAnnihilatorCoefficientEndRingHom R N a ψ = 0 ↔
      ∀ n : N, a • n = 0 → ψ.asHom.hom n = 0 := by
  constructor
  · intro h n hn
    have he := congrArg
      (fun f : End (annihilatorGroup R a N) => (f.asHom.hom ⟨n, hn⟩).val) h
    exact he
  · intro h
    apply End.ext
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro n
    apply Subtype.ext
    exact h n.val n.property

/-- The same kernel is the zero criterion for the actual first-derived coefficient map. -/
theorem principalAnnihilatorCoefficientEndRingHom_derived_zero_iff
    (a : R) (ha : IsLeftRegular a) (ψ : End N) :
    principalAnnihilatorCoefficientEndRingHom R N a ψ = 0 ↔
      (NatTrans.leftDerived ((ModuleCat.BalancedTensor.groupBifunctor R).flip.map ψ.asHom) 1).app
        (quotient.{u, v} R a) = 0 := by
  constructor
  · intro h
    apply (cancel_mono (principalRightTorOneIso.{u, v} R N a ha).hom).1
    rw [← principalAnnihilatorCoefficientEndRingHom_unit, h]
    change (principalRightTorOneIso.{u, v} R N a ha).hom ≫
        (0 : annihilatorGroup R a N ⟶ annihilatorGroup R a N) =
      (0 : ((rightTensorGroup.{u, v} R N).leftDerived 1).obj (quotient R a) ⟶ _) ≫
        (principalRightTorOneIso.{u, v} R N a ha).hom
    rw [comp_zero, zero_comp]
  · intro h
    apply End.ext
    apply (cancel_epi (principalRightTorOneIso.{u, v} R N a ha).hom).1
    rw [principalAnnihilatorCoefficientEndRingHom_unit, h]
    change (0 : ((rightTensorGroup.{u, v} R N).leftDerived 1).obj (quotient R a) ⟶ _) ≫
        (principalRightTorOneIso.{u, v} R N a ha).hom =
      (principalRightTorOneIso.{u, v} R N a ha).hom ≫
        (0 : annihilatorGroup R a N ⟶ annihilatorGroup R a N)
    rw [zero_comp, comp_zero]

end ModuleCat.RegularElement
