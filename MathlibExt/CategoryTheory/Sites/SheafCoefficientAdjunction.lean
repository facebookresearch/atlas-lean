/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Sites.Adjunction
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory

/-!
# The native sheaf coefficient adjunction and its reflective counit

When a coefficient functor already preserves sheaves, sheafifying its result
is naturally isomorphic to the literal coefficient composition. The map is
the native sheafification counit. This supplies the comparison noted as a TODO
in native `Sites.PreservesSheafification`, without defining another sheaf or
adjunction functor.

In particular, a coefficient functor that is both adjoints gives an exact
literal sheaf coefficient functor. A left-exact coefficient left adjoint stays
left exact after the native composition-and-sheafification construction.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uC vC uA vA uB vB

namespace CategoryTheory.Sheaf

variable {C : Type uC} [Category.{vC} C] (J : GrothendieckTopology C)
  {A : Type uA} [Category.{vA} A] {B : Type uB} [Category.{vB} B]
  (F : A ⥤ B) [HasWeakSheafify J B] [J.HasSheafCompose F]

/-- The literal coefficient composition is already a sheaf, so the native
sheafification counit gives the comparison from composition-and-sheafification. -/
def composeAndSheafifyIsoSheafCompose :
    composeAndSheafify J F ≅ sheafCompose J F :=
  NatIso.ofComponents
    (fun X => asIso ((sheafificationAdjunction J B).counit.app
      ((sheafCompose J F).obj X)))
    (by
      intro X Y f
      exact (sheafificationAdjunction J B).counit.naturality ((sheafCompose J F).map f))

/-- The coefficient comparison uses the original reflective counit. -/
theorem composeAndSheafifyIsoSheafCompose_hom_app (X : Sheaf J A) :
    (composeAndSheafifyIsoSheafCompose J F).hom.app X =
      (sheafificationAdjunction J B).counit.app ((sheafCompose J F).obj X) := rfl

/-- A coefficient left adjoint which also preserves sheaves makes the actual
coefficient composition preserve finite colimits. -/
theorem sheafCompose_preservesFiniteColimits_of_isLeftAdjoint [F.IsLeftAdjoint] :
    PreservesFiniteColimits (sheafCompose J F) := by
  letI : (composeAndSheafify J F).IsLeftAdjoint := inferInstance
  letI : PreservesFiniteColimits (composeAndSheafify J F) := inferInstance
  exact preservesFiniteColimits_of_natIso (composeAndSheafifyIsoSheafCompose J F)

/-- Left exactness of coefficients and of native sheafification proves left
exactness of their actual composition-and-sheafification functor. -/
theorem composeAndSheafify_preservesFiniteLimits [HasFiniteLimits A]
    [HasSheafify J B] [PreservesFiniteLimits F] :
    PreservesFiniteLimits (composeAndSheafify J F) := by
  letI : PreservesFiniteLimits ((Functor.whiskeringRight Cᵒᵖ A B).obj F) :=
    ⟨fun _ _ _ => inferInstance⟩
  change PreservesFiniteLimits (sheafToPresheaf J A ⋙
    (Functor.whiskeringRight Cᵒᵖ A B).obj F ⋙ presheafToSheaf J B)
  infer_instance

end CategoryTheory.Sheaf
