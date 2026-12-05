/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Mod.RightScalarComposition

open CategoryTheory Limits MonoidalCategory MonoidalOpposite
open CategoryTheory.Mod.RightScalarAdjunction

universe u v

attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction oppositeColimits

section

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {A B T : C} [MonObj A] [MonObj B] [MonObj T]
  (p : A ⟶ B) [IsMonHom p] (q : B ⟶ T) [IsMonHom q]

-- A whole arrow and its underlying morphism on both restriction paths.
example {V V' : RightCarrier T} (f : V ⟶ V') :
    (restriction q ⋙ restriction p).map f ≫ (restrictionComp p q).hom.app V' =
      (restrictionComp p q).hom.app V ≫ (restriction (p ≫ q)).map f :=
  (restrictionComp p q).hom.naturality f

example {V V' : RightCarrier T} (f : V ⟶ V') := restrictionComp_map_hom p q f

example (V : RightCarrier T) := restrictionComp_inv_hom p q V

variable [HasColimitsOfSize.{0, 0} (RightCarrier B)] [HasColimitsOfSize.{0, 0} (RightCarrier T)]

-- The certificate fixes the public comparator itself, not just its isomorphism type.
example (M : RightCarrier A) :
    (inductionComp p q).hom.app M = (wrapper T).functor.map
      ((Mod.extendScalarsComp p.mop q.mop).hom.app ((wrapper A).inverse.obj M)) := rfl

example {M N : RightCarrier A} (f : M ⟶ N) :
    (induction p ⋙ induction q).map f ≫ (inductionComp p q).hom.app N =
      (inductionComp p q).hom.app M ≫ (induction (p ≫ q)).map f :=
  inductionComp_naturality_unwrap p q f

example (M : RightCarrier A) := inductionComp_generator p q M
example (M : RightCarrier A) := composition_unit p q M
example (V : RightCarrier T) := composition_counit p q V
example := composition_mate p q

end
