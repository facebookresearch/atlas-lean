/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Mod.RightScalarAssociativityQuotient

open CategoryTheory Limits MonoidalCategory MonoidalOpposite
open CategoryTheory.Mod.RightScalarAdjunction

universe u v

attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction oppositeColimits

section

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {A B T U : C} [MonObj A] [MonObj B] [MonObj T] [MonObj U]
  (p : A ⟶ B) [IsMonHom p] (q : B ⟶ T) [IsMonHom q] (r : T ⟶ U) [IsMonHom r]

-- Whole natural transformations, not just an equality of the underlying restricted carriers.
example := restriction_associativity p q r

-- The original arbitrary arrow is retained by both full restriction paths.
example {V V' : RightCarrier U} (f : V ⟶ V') :
    let H := (restriction r ⋙ restriction q) ⋙ restriction p
    let l := Functor.whiskerRight (restrictionComp q r).hom (restriction p) ≫
      (restrictionComp p (q ≫ r)).hom
    let k := (Functor.associator (restriction r) (restriction q) (restriction p)).hom ≫
      Functor.whiskerLeft (restriction r) (restrictionComp p q).hom ≫
        (restrictionComp (p ≫ q) r).hom ≫ (restrictionCongr (Category.assoc p q r)).hom
    H.map f ≫ l.app V' = k.app V ≫ (restriction (p ≫ q ≫ r)).map f := by
  let l := Functor.whiskerRight (restrictionComp q r).hom (restriction p) ≫
    (restrictionComp p (q ≫ r)).hom
  exact (l.naturality f).trans
    (congrArg (fun v => v.app V ≫ (restriction (p ≫ q ≫ r)).map f)
      (restriction_associativity p q r))

variable [HasColimitsOfSize.{0, 0} (RightCarrier B)] [HasColimitsOfSize.{0, 0} (RightCarrier T)]
  [HasColimitsOfSize.{0, 0} (RightCarrier U)]

-- Use the exact canonical equality transport on scalar associativity.
example (M : RightCarrier A) :
    (inductionCongr (Category.assoc p q r)).hom.app M =
      (wrapper U).functor.map
        ((Mod.extendScalarsCongr (Category.assoc p.mop q.mop r.mop)).hom.app
          ((wrapper A).inverse.obj M)) := rfl

example : inductionAssocLeft p q r = inductionAssocRight p q r :=
  induction_associativity p q r

-- The literal first and second stages still use the quotient of each actual induction.
example (M : RightCarrier A) :
    tripleQuotient p q r M =
      RightModuleFree.freeMap U (RightModuleFree.freeGenerator B M.X ≫ (quotient p M).hom) ≫
        RightModuleFree.freeMap U
          (RightModuleFree.freeGenerator T ((induction p).obj M).X ≫
            (quotient q ((induction p).obj M)).hom) ≫
        quotient r ((induction p ⋙ induction q).obj M) := rfl

example (M : RightCarrier A) := tripleQuotient_left p q r M
example (M : RightCarrier A) := tripleQuotient_right p q r M

-- Both bracketings of the original quotient path are tested on the same arbitrary input arrow.
example {M N : RightCarrier A} (f : M ⟶ N) := tripleQuotient_onArrow p q r f

end
