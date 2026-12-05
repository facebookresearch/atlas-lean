/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Limits.OriginalWithTopContinuity

open CategoryTheory Limits TransfiniteCompositionOfShape.OriginalWithTop

universe u v w

noncomputable section
set_option autoImplicit false

variable {O : Type w} [LinearOrder O] {C : Type u} [Category.{v} C]
  {F : O ⥤ C} (s : Cocone F)

example (hs : IsColimit s) (i : O)
    (t : Cocone ((Set.principalSegIio (⊤ : WithTop O)).monotone.functor ⋙ diagram s)) :
    let h := strictTopIsColimit s hs
    s.ι.app i ≫ h.desc t = t.ι.app ((topIndex O) i) :=
  (strictTopIsColimit s hs).fac t ((topIndex O) i)

example (j : O) (h : IsColimit ((Set.principalSegIio j).cocone F))
    (i : Set.Iio j)
    (t : Cocone ((Set.principalSegIio (j : WithTop O)).monotone.functor ⋙ diagram s)) :
    let hc := strictOldIsColimit s j h
    F.map (homOfLE i.2.le) ≫ hc.desc t = t.ι.app ((oldIndex j) i) :=
  (strictOldIsColimit s j h).fac t ((oldIndex j) i)
