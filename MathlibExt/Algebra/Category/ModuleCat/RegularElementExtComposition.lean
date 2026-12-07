/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Category.ModuleCat.RegularElementExtFunctor
public import MathlibExt.CategoryTheory.Abelian.Ext.ContravariantConnectingNaturality

/-!
# Composition of principal-presentation Ext transport

Presentation maps a*t=s*a' and a'*t'=s'*a'' compose to
a*(t*t')=(s*s')*a''. The coefficient-action cokernel map sends m
to g(m*t). Two such maps therefore send m to g'(g(m*(t*t'))),
with the same order as source precomposition in Ext.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

universe u v

namespace ModuleCat.RegularElement

variable (R : Type u) [Ring R]

/-- The defining relations of successive presentation maps imply the
relation for their composite, without a commutativity assumption on R. -/
theorem presentation_composite_relation (a a' a'' t s t' s' : R)
    (h : a * t = s * a') (h' : a' * t' = s' * a'') :
    a * (t * t') = (s * s') * a'' := by
  calc
    _ = (a * t) * t' := (mul_assoc _ _ _).symm
    _ = (s * a') * t' := congrArg (fun r => r * t') h
    _ = s * (a' * t') := mul_assoc _ _ _
    _ = s * (s' * a'') := congrArg (fun r => s * r) h'
    _ = _ := (mul_assoc _ _ _).symm

private theorem coefficientMap_representative (a a' t s : R)
    (h : a * t = s * a') {M M' : ModuleCat.{max u v} Rᵐᵒᵖ}
    (g : M ⟶ M') (m : M) :
    (coefficientPresentationCokernelMap R a a' t s h g).hom
        ((cokernel.π (AddCommGrpCat.ofHom (coefficientRightAction R a M))).hom m) =
      (cokernel.π (AddCommGrpCat.ofHom (coefficientRightAction R a' M'))).hom
        (g.hom (coefficientRightAction R t M m)) :=
  ConcreteCategory.congr_hom (coefficientPresentationCokernelMap_π R a a' t s h g) m

/-- Simultaneous source/coefficient cokernel transport composes in the
same order as the two presentation maps and the two coefficient maps. -/
@[reassoc]
theorem coefficientPresentationCokernelMap_comp (a a' a'' t s t' s' : R)
    (h : a * t = s * a') (h' : a' * t' = s' * a'')
    {M M' M'' : ModuleCat.{max u v} Rᵐᵒᵖ} (g : M ⟶ M') (g' : M' ⟶ M'') :
    coefficientPresentationCokernelMap R a a' t s h g ≫
        coefficientPresentationCokernelMap R a' a'' t' s' h' g' =
      coefficientPresentationCokernelMap R a a'' (t * t') (s * s')
        (presentation_composite_relation R a a' a'' t s t' s' h h') (g ≫ g') := by
  apply (cancel_epi (cokernel.π (AddCommGrpCat.ofHom (coefficientRightAction R a M)))).1
  apply AddCommGrpCat.ext
  intro m
  change (coefficientPresentationCokernelMap R a' a'' t' s' h' g').hom
      ((coefficientPresentationCokernelMap R a a' t s h g).hom
        ((cokernel.π (AddCommGrpCat.ofHom (coefficientRightAction R a M))).hom m)) = _
  rw [coefficientMap_representative, coefficientMap_representative,
    coefficientMap_representative]
  change (cokernel.π (AddCommGrpCat.ofHom (coefficientRightAction R a'' M''))).hom
      (g'.hom (MulOpposite.op t' • g.hom (MulOpposite.op t • m))) =
    (cokernel.π (AddCommGrpCat.ofHom (coefficientRightAction R a'' M''))).hom
      (g'.hom (g.hom (MulOpposite.op (t * t') • m)))
  rw [← g.hom.map_smul, ← mul_smul]
  rfl

/-- Applying two Ext source/coefficient transports and then reading in the
last principal cokernel agrees with the one composite presentation map. -/
theorem quotientExtOneIso_composition (a a' a'' t s t' s' : R)
    (ha : IsLeftRegular a) (ha' : IsLeftRegular a') (ha'' : IsLeftRegular a'')
    (h : a * t = s * a') (h' : a' * t' = s' * a'')
    {M M' M'' : ModuleCat.{max u v} Rᵐᵒᵖ} (g : M ⟶ M') (g' : M' ⟶ M'') :
    (((extFunctor 1).map (quotientMap.{u, v} R a a' t s h).op).app M ≫
        (extFunctorObj (quotient.{u, v} R a') 1).map g) ≫
      (((extFunctor 1).map (quotientMap.{u, v} R a' a'' t' s' h').op).app M' ≫
        (extFunctorObj (quotient.{u, v} R a'') 1).map g') ≫
      (quotientExtOneIso R M'' a'' ha'').hom =
    (quotientExtOneIso R M a ha).hom ≫
      coefficientPresentationCokernelMap R a a'' (t * t') (s * s')
        (presentation_composite_relation R a a' a'' t s t' s' h h') (g ≫ g') := by
  let m := ((extFunctor 1).map (quotientMap.{u, v} R a a' t s h).op).app M ≫
    (extFunctorObj (quotient.{u, v} R a') 1).map g
  let m' := ((extFunctor 1).map (quotientMap.{u, v} R a' a'' t' s' h').op).app M' ≫
    (extFunctorObj (quotient.{u, v} R a'') 1).map g'
  have h1 : m ≫ (quotientExtOneIso R M' a' ha').hom =
      (quotientExtOneIso R M a ha).hom ≫ coefficientPresentationCokernelMap R a a' t s h g := by
    simpa only [Category.assoc] using quotientExtOneIso_naturality R a a' t s ha ha' h g
  have h2 : m' ≫ (quotientExtOneIso R M'' a'' ha'').hom =
      (quotientExtOneIso R M' a' ha').hom ≫
        coefficientPresentationCokernelMap R a' a'' t' s' h' g' := by
    simpa only [Category.assoc] using quotientExtOneIso_naturality R a' a'' t' s' ha' ha'' h' g'
  change m ≫ m' ≫ (quotientExtOneIso R M'' a'' ha'').hom = _
  rw [h2, ← Category.assoc, h1, Category.assoc,
    coefficientPresentationCokernelMap_comp]

/-- The signed connecting maps of the two principal presentations commute
with a presentation/coefficient map in every degree, beyond the Ext-one chart. -/
theorem principal_connecting_naturality (a a' t s : R)
    (ha : IsLeftRegular a) (ha' : IsLeftRegular a') (h : a * t = s * a')
    {M M' : ModuleCat.{max u v} Rᵐᵒᵖ} (g : M ⟶ M') (n : ℕ)
    (x : Ext (rightRegular.{u, v} R) M n) :
    Ext.δ (Y := M') (sequence_shortExact.{u, v} R a' ha') n (n + 1) rfl
        (((Ext.mk₀ (leftMultiplication.{u, v} R t)).comp x (zero_add n)).comp
          (Ext.mk₀ g) (add_zero n)) =
      ((Ext.mk₀ (quotientMap.{u, v} R a a' t s h)).comp
        (Ext.δ (Y := M) (sequence_shortExact.{u, v} R a ha) n (n + 1) rfl x)
        (zero_add (n + 1))).comp (Ext.mk₀ g) (add_zero (n + 1)) :=
  Ext.δ_naturality (sequence_shortExact.{u, v} R a ha)
    (sequence_shortExact.{u, v} R a' ha') (principalPresentationMap.{u, v} R a a' t s h) g n x

end ModuleCat.RegularElement
