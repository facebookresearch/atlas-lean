/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Sites.SheafTorsorAction
public import Mathlib.AlgebraicGeometry.Sites.AffineEtale

/-!
# Tests for torsors under a sheaf of modules as torsors under its sheaf of groups
-/

@[expose] public section

namespace MathlibExtTest.CategoryTheory.Sites.SheafTorsorAction

open _root_.CategoryTheory _root_.AlgebraicGeometry MathlibExt.CategoryTheory.SheafTorsorGroupoids

universe w v u

section General

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Type w} [Ring R]
  [J.HasSheafCompose (SheafTorsor.moduleToGrp R)] {M : Sheaf J (ModuleCat.{w} R)}

/-- The sections of the sheaf of groups underlying `M` are the sections of `M`, made
multiplicative. -/
example (U : Cᵒᵖ) :
    (groupSets J (SheafTorsor.groupSheaf M)).obj.obj U = Multiplicative (M.obj.obj U) :=
  rfl

/-- An `M`-torsor is a torsor under the sheaf of groups underlying `M`. -/
example (T : SheafTorsor M) : IsTorsor J (SheafTorsor.groupSheaf M) T.toAction :=
  T.isTorsor_toAction

/-- The action attached to an `M`-torsor. -/
example (T : SheafTorsor M) (U : Cᵒᵖ) (p : T.P.obj.obj U) (m : M.obj.obj U) :
    T.toAction.action.app U (p, Multiplicative.ofAdd m) = T.act U p m :=
  T.toAction_action_app U (p, Multiplicative.ofAdd m)

/-- Torsors under the sheaf of groups underlying `M` give back `M`-torsors. -/
example [HasSheafify J (Type w)] (X : TorsorGroupoid J (SheafTorsor.groupSheaf M)) :
    (SheafTorsor.equivTorsorGroupoid.symm X).toAction = X.of.obj :=
  rfl

/-- Equivariant maps of the actions are morphisms of `M`-torsors. -/
example {T T' : SheafTorsor M}
    (f : SheafTorsor.toActionFunctor.obj T ⟶ SheafTorsor.toActionFunctor.obj T') :
    SheafTorsor.toActionFunctor.map (SheafTorsor.fullyFaithfulToActionFunctor.preimage f) = f :=
  SheafTorsor.fullyFaithfulToActionFunctor.map_preimage f

end General

/-- On the small étale site of a scheme, with the integer coefficients of the étale torsion
cohomology, torsors under a sheaf of modules are the torsors under its sheaf of groups. -/
noncomputable example (X : Scheme.{0})
    (M : Sheaf X.smallEtaleTopology (ModuleCat.{1} (ULift.{1} ℤ))) :
    SheafTorsor M ≃ TorsorGroupoid X.smallEtaleTopology (SheafTorsor.groupSheaf M) :=
  SheafTorsor.equivTorsorGroupoid

end MathlibExtTest.CategoryTheory.Sites.SheafTorsorAction
