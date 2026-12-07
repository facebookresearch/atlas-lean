/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.CategoryTheory.Tricategory.RawComposition

/-!
# Raw composition on the endomorphisms of an idempotent 1-cell

The object and morphism readbacks retain the order of the two inputs. The unit
and tensor comparisons retain the inverse orientation of the pseudofunctor constraints.
-/

noncomputable section

open CategoryTheory Bicategory MonoidalCategory TricategoryStruct

universe x w v u

variable {B : Type u} [TricategoryStruct.{x, w, v, u} B]
  {a : B} (f : a ⟶ a) (h : f ≫ f = f)

example : EndMonoidal f × EndMonoidal f ⥤ EndMonoidal f := rawCompositionFunctor f h

example : (rawCompositionFunctor f h).CoreMonoidal := rawCompositionCoreMonoidal f h

example : (rawCompositionFunctor f h).Monoidal := inferInstance

example (X Y : EndMonoidal f) :
    (rawCompositionFunctor f h).obj (X, Y) = h ▸ (X ⊗ₜ Y) := rawCompositionFunctor_obj f h X Y

example (X Y : EndMonoidal f) :
    HEq ((rawCompositionFunctor f h).obj (X, Y)) (X ⊗ₜ Y) :=
  rawCompositionFunctor_obj_heq f h X Y

example {X X' Y Y' : EndMonoidal f} (s : X ⟶ X') (t : Y ⟶ Y') :
    HEq ((rawCompositionFunctor f h).map (X := (X, Y)) (Y := (X', Y')) (s, t))
      ((comp' (B := B) (a := a) (b := a) (c := a)).map₂
        (a := (f, f)) (b := (f, f)) (f := (X, Y)) (g := (X', Y')) (s, t)) :=
  rawCompositionFunctor_map_heq f h s t

example :
    HEq (Functor.LaxMonoidal.ε (rawCompositionFunctor f h)) (comp'.mapId (f, f)).inv :=
  rawCompositionFunctor_unit_heq f h

example (X Y X' Y' : EndMonoidal f) :
    HEq (Functor.LaxMonoidal.μ (rawCompositionFunctor f h) (X, Y) (X', Y'))
      ((comp' (B := B) (a := a) (b := a) (c := a)).mapComp
        (a := (f, f)) (b := (f, f)) (c := (f, f)) (X, Y) (X', Y')).inv :=
  rawCompositionFunctor_tensor_heq f h X Y X' Y'
