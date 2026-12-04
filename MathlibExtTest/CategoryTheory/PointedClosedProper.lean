/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua, Codex
module

public import MathlibExt.CategoryTheory.Monoidal.Pointed.Closed
public import MathlibExt.AlgebraicTopology.ModelCategory.UnderOverProperQuillen

/-!
# Clients of the original pointed closed factory and Under/Over model maps

The based Hom adjunction uses the same smash maps and terminal point. The model
clients retain the original free/forgetful and base-change adjunctions and inherit
properness from the given base model.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

universe u v

open CategoryTheory Limits Functor HomotopicalAlgebra

namespace PointedClosedProperClients

section Closed

variable {C : Type u} [Category.{v} C]
  [CartesianMonoidalCategory C] [SymmetricCategory C] [MonoidalClosed C]
  [HasFiniteColimits C] [HasPullbacks C] (P : C) (hP : IsTerminal P)

/-- The original smash functor has the complete original based-Hom right adjoint. -/
def originalAdjunction (X : Under P) :
    (Pointed.smash P hP).obj X ⊣ Pointed.basedInternalHom P hP X :=
  Pointed.smashBasedHomAdjunction P hP X

omit [SymmetricCategory C] in
/-- Both functions of the adjunction are inverse on every original pointed arrow. -/
theorem bothHomInverses (X Z Y : Under P)
    (f : ((Pointed.smash P hP).obj X).obj Z ⟶ Y)
    (g : Z ⟶ (Pointed.basedInternalHom P hP X).obj Y) :
    ((originalAdjunction P hP X).homEquiv Z Y).symm
        ((originalAdjunction P hP X).homEquiv Z Y f) = f ∧
      (originalAdjunction P hP X).homEquiv Z Y
        (((originalAdjunction P hP X).homEquiv Z Y).symm g) = g :=
  ⟨((originalAdjunction P hP X).homEquiv Z Y).symm_apply_apply f,
    ((originalAdjunction P hP X).homEquiv Z Y).apply_symm_apply g⟩

/-- The chosen closed dictionary belongs to the chosen original smash dictionary. -/
example :
    letI : MonoidalCategory (Under P) := Pointed.smashMonoidalCategory P hP
    MonoidalClosed (Under P) := Pointed.smashMonoidalClosed P hP

end Closed

section Models

variable {C : Type u} [Category.{v} C] [ModelCategory C]

example (S : C) : ModelCategory (Under S) := inferInstance
example (S : C) : ModelCategory (Over S) := inferInstance

/-- Both free/forgetful pairs are Quillen for their original created model classes. -/
theorem freeForgetPairs (S : C) :
    (Under.costarAdjForget S).IsQuillenAdjunction ∧
      (Over.forgetAdjStar S).IsQuillenAdjunction :=
  ⟨Under.costarAdjForget_isQuillenAdjunction S, Over.forgetAdjStar_isQuillenAdjunction S⟩

/-- Both base-change pairs keep the original pushout and pullback maps. -/
theorem baseChangePairs {S T : C} (f : S ⟶ T) :
    (Under.mapPushoutAdj f).IsQuillenAdjunction ∧
      (Over.mapPullbackAdj f).IsQuillenAdjunction :=
  ⟨Under.mapPushoutAdj_isQuillenAdjunction f, Over.mapPullbackAdj_isQuillenAdjunction f⟩

example (S : C) [IsLeftProper C] : IsLeftProper (Under S) := inferInstance
example (S : C) [IsRightProper C] : IsRightProper (Under S) := inferInstance
example (S : C) [IsLeftProper C] : IsLeftProper (Over S) := inferInstance
example (S : C) [IsRightProper C] : IsRightProper (Over S) := inferInstance

end Models

end PointedClosedProperClients
