/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Sites.PresheafPseudoTorsor
public import Mathlib.AlgebraicGeometry.Sites.AffineEtale

/-!
# Tests for the sheafification of a locally nonempty pseudo-torsor
-/

@[expose] public section

namespace MathlibExtTest.CategoryTheory.Sites.PresheafPseudoTorsor

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe v u

section General

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Type (max u v)} [Ring R]
  {M : Sheaf J (ModuleCat.{max u v} R)} [J.HasSheafCompose (forget (ModuleCat.{max u v} R))]

/-- A torsor is a locally nonempty pseudo-torsor, with the same presheaf of sets and action. -/
def ofSheafTorsor (T : SheafTorsor M) : PresheafPseudoTorsor M where
  Q := T.P.obj
  act := T.act
  act_zero := T.act_zero
  act_add := T.act_add
  act_map := T.act_map
  bijective := T.bijective
  locallyNonempty := T.locallyNonempty

/-- The sheaf of sets of the sheafified torsor is the sheafification of `Q`. -/
example (T : PresheafPseudoTorsor M) :
    T.sheafify.P = (presheafToSheaf J (Type (max u v))).obj T.Q :=
  rfl

/-- The sheafification map is equivariant. -/
example (T : PresheafPseudoTorsor M) (U : Cᵒᵖ) (q : T.Q.obj U) (m : M.obj.obj U) :
    T.toSheafify.app U (T.act U q m) = T.sheafify.act U (T.toSheafify.app U q) m :=
  T.toSheafify_act U q m

/-- On the image of the sheafification map, the action is computed in `Q`. -/
example (T : PresheafPseudoTorsor M) (U : Cᵒᵖ) (q : T.Q.obj U) (m m' : M.obj.obj U) :
    T.sheafify.act U (T.sheafify.act U (T.toSheafify.app U q) m) m' =
      T.toSheafify.app U (T.act U q (m + m')) := by
  rw [← T.toSheafify_act, ← T.toSheafify_act, T.act_add]

/-- Sheafifying a torsor, seen as a pseudo-torsor, gives a torsor with an equivariant map from the
original one. -/
example (T : SheafTorsor M) (U : Cᵒᵖ) (p : T.P.obj.obj U) (m : M.obj.obj U) :
    (ofSheafTorsor T).toSheafify.app U (T.act U p m) =
      (ofSheafTorsor T).sheafify.act U ((ofSheafTorsor T).toSheafify.app U p) m :=
  (ofSheafTorsor T).toSheafify_act U p m

end General

/-- On the small étale site of a scheme, with the integer coefficients of the étale torsion
cohomology, a locally nonempty pseudo-torsor sheafifies to a torsor. -/
noncomputable example (X : Scheme.{0})
    (M : Sheaf X.smallEtaleTopology (ModuleCat.{1} (ULift.{1} ℤ)))
    (T : PresheafPseudoTorsor M) : SheafTorsor M :=
  T.sheafify

end MathlibExtTest.CategoryTheory.Sites.PresheafPseudoTorsor
