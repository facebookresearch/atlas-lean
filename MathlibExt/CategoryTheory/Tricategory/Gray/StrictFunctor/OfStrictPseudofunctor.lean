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

public import MathlibExt.CategoryTheory.Tricategory.Gray.StrictFunctor
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Ext

/-!
# Prescribed-object strict functors from native strict pseudofunctors

The underlying object and cell maps are retained. The two whiskering laws
are the given pseudofunctor laws after its strict comparison Isos are read
as their prescribed equality transports.
-/

@[expose] public section

namespace CategoryTheory.Gray.StrictFunctor

open Category Bicategory

universe w₁ v₁ u₁ w₂ v₂ u₂

variable {A : Type u₁} [Bicategory.{w₁, v₁} A]
  {C : Type u₂} [Bicategory.{w₂, v₂} C]

/-- Retain all cell maps of a native strict pseudofunctor with its prescribed object map. -/
def ofStrictPseudofunctor (F : StrictPseudofunctor A C) : StrictFunctor A C F.obj where
  map := F.map
  map₂ := F.map₂
  map_id := F.map_id
  map_comp := F.map_comp
  map₂_id := F.map₂_id
  map₂_comp := F.map₂_comp
  map₂_whiskerLeft := by
    intro a b c f g g' beta
    simpa only [StrictPseudofunctor.mapComp_eq_eqToIso, eqToIso.hom, eqToIso.inv] using
      F.map₂_whisker_left f beta
  map₂_whiskerRight := by
    intro a b c f f' alpha g
    simpa only [StrictPseudofunctor.mapComp_eq_eqToIso, eqToIso.hom, eqToIso.inv] using
      F.map₂_whisker_right alpha g

/-- The native 1-cell map is retained exactly. -/
@[simp] theorem ofStrictPseudofunctor_map (F : StrictPseudofunctor A C)
    {a b : A} (f : a ⟶ b) : (ofStrictPseudofunctor F).map f = F.map f := rfl

/-- The native 2-cell map is retained exactly. -/
@[simp] theorem ofStrictPseudofunctor_map₂ (F : StrictPseudofunctor A C)
    {a b : A} {f g : a ⟶ b} (eta : f ⟶ g) :
    (ofStrictPseudofunctor F).map₂ eta = F.map₂ eta := rfl

section Strict

variable [Bicategory.Strict A] [Bicategory.Strict C]

/-- Converting the native strict pseudofunctor retains its whole original pseudofunctor. -/
theorem ofStrictPseudofunctor_toPseudofunctor (F : StrictPseudofunctor A C) :
    (ofStrictPseudofunctor F).toStrictPseudofunctor.toPseudofunctor = F.toPseudofunctor := by
  refine Pseudofunctor.ext' rfl ?_ ?_
  · intro a
    change HEq (eqToIso (F.map_id a)) (F.mapId a)
    exact heq_of_eq (F.mapId_eq_eqToIso a).symm
  · intro a b c f g
    change HEq (eqToIso (F.map_comp f g)) (F.mapComp f g)
    exact heq_of_eq (F.mapComp_eq_eqToIso f g).symm

/-- The prescribed-object strict functor is recovered with both complete cell maps. -/
theorem ofStrictPseudofunctor_toStrictPseudofunctor
    {obj : A → C} (F : StrictFunctor A C obj) :
    ofStrictPseudofunctor F.toStrictPseudofunctor = F := by
  apply StrictFunctor.ext
  · intro a b f
    rfl
  · intro a b f g eta
    rfl

end Strict

end CategoryTheory.Gray.StrictFunctor

#print axioms CategoryTheory.Gray.StrictFunctor.ofStrictPseudofunctor
#print axioms CategoryTheory.Gray.StrictFunctor.ofStrictPseudofunctor_toPseudofunctor
#print axioms CategoryTheory.Gray.StrictFunctor.ofStrictPseudofunctor_toStrictPseudofunctor
