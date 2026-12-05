/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Mod.RightScalarAdjunction

open CategoryTheory Limits MonoidalCategory MonoidalOpposite
open CategoryTheory.Mod.RightScalarAdjunction

universe u v

attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction

section

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {A B : C} [MonObj A] [MonObj B] (p : A ⟶ B) [IsMonHom p]

example {M N : RightCarrier B} (f : M ⟶ N) : ((restriction p).map f).hom = f.hom :=
  restriction_map p f

example (M : RightCarrier B) :
    ModObj.smul (M := mop A) (X := ((restriction p).obj M).X) =
      (M.X ◁ p) ≫ ModObj.smul (M := mop B) (X := M.X) := restriction_action p M

variable [HasColimitsOfSize.{0, 0} (RightCarrier B)]

-- The full unwrapped generator equation, on an arbitrary right module arrow.
example {M N : RightCarrier A} (f : M ⟶ N) :
    quotient p M ≫ (induction p).map f = (RightModuleFree.functor B).map f.hom ≫ quotient p N :=
  induction_map_quotient p f

-- The component identities are for the actual original adjunction at p.mop.
example (M : OppositeCarrier A) := unit_unwrap p M
example (V : OppositeCarrier B) := counit_unwrap p V

-- Read back both components on arbitrary wrapped right modules, including the quotient leg.
example (M : RightCarrier A) := unit_hom p M
example (V : RightCarrier B) := counit_quotient p V

example : Mod.comap p.mop ⋙ (RightModuleFree.moduleEquivalence A).functor =
    (RightModuleFree.moduleEquivalence B).functor ⋙ restriction p := restriction_unwrap p

example := induction_unwrap p

end
