/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import Mathlib.CategoryTheory.Bicategory.SingleObj
public import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor
public import MathlibExt.CategoryTheory.Bicategory.CoherentLoop.IntegerFunctor

/-!
# The actual local pseudofunctor of the integer-loop source

The integer source has one object, integer one-morphisms under addition, and
only identity two-morphisms. Its local pseudofunctor sends the positive and
negative generators to the same chosen forward and inverse loop. All weak
composition and unit comparisons come from the constructed monoidal functor,
so their coherence is an output proof rather than an action assumption.

The source fundamental two-groupoid comparison and full monoidal Bicat action,
including its actual self-interchanger, remain separate obligations.
-/

@[expose] public section

namespace CategoryTheory.Bicategory.CoherentLoop

open CategoryTheory Category Bicategory

universe w v u wC uC

variable {B : Type u} [Bicategory.{w, v} B] {a : B}

section MonoidalLift

variable {C : Type uC} [Category.{wC} C] [MonoidalCategory C]

/-- A monoidal endomorphism functor gives the corresponding actual lax bicategory functor. -/
def monoidalEndLaxFunctor (F : C ⥤ EndMonoidal a) [F.LaxMonoidal] :
    MonoidalSingleObj C ⥤ᴸ B where
  obj _ := a
  map f := F.obj f
  map₂ η := F.map η
  map₂_id f := F.map_id f
  map₂_comp η θ := F.map_comp η θ
  mapId _ := Functor.LaxMonoidal.ε F
  mapComp f g := Functor.LaxMonoidal.μ F f g
  mapComp_naturality_left η g := (Functor.LaxMonoidal.μ_natural_left F η g).symm
  mapComp_naturality_right f _ _ η := (Functor.LaxMonoidal.μ_natural_right F f η).symm
  map₂_associator f g h := Functor.LaxMonoidal.associativity F f g h
  map₂_leftUnitor f := by
    with_unfolding_all
      exact (Functor.LaxMonoidal.left_unitality_inv F f).symm
  map₂_rightUnitor f := by
    with_unfolding_all
      exact (Functor.LaxMonoidal.right_unitality_inv F f).symm

/-- The full pseudofunctor retains the same whole invertible unit and composition comparisons. -/
def monoidalEndPseudofunctor (F : C ⥤ EndMonoidal a) [F.Monoidal] :
    MonoidalSingleObj C ⥤ᵖ B :=
  Pseudofunctor.mkOfLax (monoidalEndLaxFunctor F)
    { mapIdIso _ := by
        with_unfolding_all
          exact (Functor.Monoidal.εIso F).symm
      mapCompIso f g := by
        with_unfolding_all
          exact (Functor.Monoidal.μIso F f g).symm
      mapIdIso_inv := by
        intro x
        with_unfolding_all
          exact Functor.Monoidal.εIso_hom F
      mapCompIso_inv f g := by
        with_unfolding_all
          exact Functor.Monoidal.μIso_hom F f g }

end MonoidalLift

/-- The integral-loop bicategory with its actual source associator and unitors. -/
abbrev IntegerLoopBicategory := MonoidalSingleObj IntegerLetters

/-- The actual local integer-loop pseudofunctor constructed from both prescribed caps. -/
def integerPseudofunctor (e : a ≌ a) : IntegerLoopBicategory ⥤ᵖ B :=
  monoidalEndPseudofunctor (integerFunctor e)

/-- The integer source's single point maps to the original loop object. -/
theorem integerPseudofunctor_object (e : a ≌ a) (x : IntegerLoopBicategory) :
    (integerPseudofunctor e).obj x = a := rfl

/-- The positive source generator is the literal original forward loop. -/
theorem integerPseudofunctor_generator (e : a ≌ a) :
    (integerPseudofunctor e).map
      (X := MonoidalSingleObj.star IntegerLetters) (Y := MonoidalSingleObj.star IntegerLetters)
      (Discrete.mk (Multiplicative.ofAdd 1)) = e.hom := by
  with_unfolding_all exact integerFunctor_generator e

/-- The negative source generator is the literal original chosen inverse loop. -/
theorem integerPseudofunctor_inverse_generator (e : a ≌ a) :
    (integerPseudofunctor e).map
      (X := MonoidalSingleObj.star IntegerLetters) (Y := MonoidalSingleObj.star IntegerLetters)
      (Discrete.mk (Multiplicative.ofAdd (-1))) = e.inv := by
  with_unfolding_all exact integerFunctor_inverse_generator e

/-- The whole weak composition map retains the same constructed integer multiplication. -/
theorem integerPseudofunctor_mapComp (e : a ≌ a) (m n : IntegerLetters) :
    (integerPseudofunctor e).mapComp
      (a := MonoidalSingleObj.star IntegerLetters) (b := MonoidalSingleObj.star IntegerLetters)
      (c := MonoidalSingleObj.star IntegerLetters) m n =
        (integerComposition e m.as.toAdd n.as.toAdd).symm := by
  have h := congrArg Iso.symm (integerFunctor_muIso e m n)
  with_unfolding_all exact h

/-- The whole weak unit map retains the same constructed integer-zero comparison. -/
theorem integerPseudofunctor_mapId (e : a ≌ a) (x : IntegerLoopBicategory) :
    (integerPseudofunctor e).mapId x = (integerUnit e).symm := by
  have h := congrArg Iso.symm (integerFunctor_epsilonIso e)
  with_unfolding_all exact h


end CategoryTheory.Bicategory.CoherentLoop
