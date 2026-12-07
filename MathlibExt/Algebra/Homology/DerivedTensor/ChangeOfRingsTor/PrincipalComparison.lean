/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DerivedTensor.ChangeOfRingsTor.EdgeNaturality
public import MathlibExt.Algebra.Homology.DerivedTensor.PrincipalTor

/-!
# Principal-resolution computation of the ordinary change-of-rings abutment

For a regular element a of a commutative ring R, the existing actual two-term projective
resolution computes first Tor of R/aR as the coefficient annihilator. The native module
braiding puts the abutment's left-tensor convention into that existing resolution's
right-tensor convention. Deriving this earned ordinary isomorphism and applying the
existing principal comparison computes the change-of-rings Tor₁ abutment.

Every coefficient map preserves the comparison. No flatness, nonzero class or desired
resolution-to-Tor isomorphism is supplied as input. The opposite ring records the original
right-module principal quotient, and commutativity supplies the tensor symmetry.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.MonoidalCategory MulOpposite

universe u

namespace ModuleCat.DerivedTensor.ChangeOfRingsTor

variable {R S : Type u} [CommRing R] [CommRing S]

/-- Actual module braiding compares the two ordinary coefficient-tensor conventions. -/
def principalTensorConventionIso (N : ModuleCat.{u} Rᵐᵒᵖ) :
    (curriedTensor (ModuleCat.{u} Rᵐᵒᵖ)).obj N ≅
      (curriedTensor (ModuleCat.{u} Rᵐᵒᵖ)).flip.obj N :=
  NatIso.ofComponents (fun M => β_ N M)
    (fun {M M'} g => by
      simpa only [tensorHom_id, id_tensorHom] using braiding_naturality (𝟙 N) g)

/-- The actual tensor-convention comparison is natural in the coefficient module. -/
theorem principalTensorConventionIso_coefficient_naturality
    {N N' : ModuleCat.{u} Rᵐᵒᵖ} (g : N ⟶ N') :
    (curriedTensor (ModuleCat.{u} Rᵐᵒᵖ)).map g ≫
        (principalTensorConventionIso N').hom =
      (principalTensorConventionIso N).hom ≫
        (curriedTensor (ModuleCat.{u} Rᵐᵒᵖ)).flip.map g := by
  apply NatTrans.ext
  funext M
  simpa only [tensorHom_id, id_tensorHom] using braiding_naturality g (𝟙 M)

/-- The existing principal projective resolution computes the actual change-of-rings
Tor₁ abutment as the scalar annihilator in the restricted coefficient module. -/
def principalAbutmentIso (f : Rᵐᵒᵖ →+* S) (a : R) (ha : IsLeftRegular a)
    (N : ModuleCat.{u} S) :
    abutment f N (ModuleCat.RegularElement.quotient.{u, u} R a) 1 ≅
      Principal.annihilator R a ((ModuleCat.restrictScalars f).obj N) :=
  (NatIso.leftDerived (principalTensorConventionIso ((ModuleCat.restrictScalars f).obj N)) 1).
    app (ModuleCat.RegularElement.quotient.{u, u} R a) ≪≫
      (Principal.torOneNatIso R a ha).app ((ModuleCat.restrictScalars f).obj N)

/-- Every actual coefficient map preserves the earned principal abutment computation. -/
theorem principalAbutmentIso_coefficient_naturality (f : Rᵐᵒᵖ →+* S)
    (a : R) (ha : IsLeftRegular a) {N N' : ModuleCat.{u} S} (g : N ⟶ N') :
    abutmentCoefficientMap f g (ModuleCat.RegularElement.quotient.{u, u} R a) 1 ≫
        (principalAbutmentIso f a ha N').hom =
      (principalAbutmentIso f a ha N).hom ≫
        Principal.annihilatorMap R a ((ModuleCat.restrictScalars f).map g) := by
  let h := (ModuleCat.restrictScalars f).map g
  have h₁ := congrArg (fun τ => τ.app (ModuleCat.RegularElement.quotient.{u, u} R a))
    (NatIso.leftDerived_hom_naturality (principalTensorConventionIso ((ModuleCat.restrictScalars f).obj N))
      (principalTensorConventionIso ((ModuleCat.restrictScalars f).obj N'))
      ((curriedTensor (ModuleCat.{u} Rᵐᵒᵖ)).map h)
      ((curriedTensor (ModuleCat.{u} Rᵐᵒᵖ)).flip.map h)
      (principalTensorConventionIso_coefficient_naturality h) 1)
  have h₂ := (Principal.torOneNatIso R a ha).hom.naturality h
  change _ ≫ ((NatIso.leftDerived (principalTensorConventionIso _ ) 1).hom.app _ ≫
      (Principal.torOneNatIso R a ha).hom.app _) =
    ((NatIso.leftDerived (principalTensorConventionIso _ ) 1).hom.app _ ≫
      (Principal.torOneNatIso R a ha).hom.app _) ≫ _
  rw [← Category.assoc, h₁, Category.assoc, h₂, ← Category.assoc]

end ModuleCat.DerivedTensor.ChangeOfRingsTor
