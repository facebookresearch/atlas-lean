/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Limits.OriginalFrontPrepend

open CategoryTheory Limits TransfiniteCompositionOfShape.FrontPrepend

universe u v w

noncomputable section
set_option autoImplicit false

variable {C : Type u} [Category.{v} C]
  {J : Type w} [LinearOrder J] [OrderBot J] [SuccOrder J] [WellFoundedLT J]
  {X Y Z : C} {g : Y ⟶ Z} (c : TransfiniteCompositionOfShape J g) (f : X ⟶ Y)

example {i j : J} (p : i ⟶ j) :
    let H := append c f
    H.F.map (homOfLE (Order.le_succ (⊥ : WithBot J))) = f ≫ c.isoBot.inv ∧
      H.F.map (WithBot.coe_mono.functor.map p) = c.F.map p ∧
      H.incl.app (j : WithBot J) = c.incl.app j :=
  ⟨append_first c f, append_map c f p, append_incl c f j⟩

example (j : J) (T : Cocone (append c f).F) :
    c.incl.app j ≫ (append c f).isColimit.desc T = T.ι.app (j : WithBot J) :=
  ((congrArg (fun m => m ≫ (append c f).isColimit.desc T) (append_incl c f j)).symm).trans
    ((append c f).isColimit.fac T (j : WithBot J))

example : (append c f).isoBot.inv ≫ (append c f).incl.app ⊥ = f ≫ g :=
  (append c f).fac
