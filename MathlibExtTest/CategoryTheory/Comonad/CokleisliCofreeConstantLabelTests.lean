/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Comonad.CokleisliEilenbergMoore
import all MathlibExtTest.CategoryTheory.Comonad.CokleisliTests

/-! An inhabited environment coalgebra with only the `true` label is not cofree up to
isomorphism. Any cofree carrier with a point also has a point labelled `false`. -/

open CategoryTheory Comonad

noncomputable section

namespace CokleisliTests.ConstantLabel

open CokleisliTests.Environment (env)

private def constantTrue : env.Coalgebra where
  A := PUnit
  a := ↾fun u ↦ (true, u)
  counit := by ext u; rfl
  coassoc := by ext u; rfl

private abbrev cofreeAt (X : Cokleisli env) := (cokleisliToCofreeCoalgebra env).obj X

private theorem sourceLabel (u : constantTrue.A) : (constantTrue.a u).1 = true := rfl

private theorem cofreeFalse (X : Cokleisli env) (x : X.of) :
    ((cofreeAt X).a (false, x)).1 = false := rfl

example (X : Cokleisli env) (x : X.of) : ((cofreeAt X).a (true, x)).1 = true := rfl

private theorem noCofreeIso (X : Cokleisli env) (e : constantTrue ≅ cofreeAt X) : False := by
  let x : X.of := (e.hom.f PUnit.unit).2
  let p : (cofreeAt X).A := (false, x)
  let u : constantTrue.A := e.inv.f p
  have reached : e.hom.f u = p :=
    congrArg (fun k : cofreeAt X ⟶ cofreeAt X ↦ k.f p) e.inv_hom_id
  have preserves :=
    congrArg (fun k : constantTrue.A ⟶ env.obj (cofreeAt X).A ↦ (k u).1) e.hom.h
  change (constantTrue.a u).1 = ((cofreeAt X).a (e.hom.f u)).1 at preserves
  rw [sourceLabel, reached] at preserves
  exact Bool.noConfusion (preserves.trans (cofreeFalse X x))

example : ¬ (cokleisliToCofreeCoalgebra env).essImage constantTrue := by
  rintro ⟨X, ⟨e⟩⟩
  exact noCofreeIso X e.symm

end CokleisliTests.ConstantLabel
