/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.ComputerScience.KleisliTripleMonad
import Mathlib.CategoryTheory.Monad.Types

@[expose] public section

namespace MathlibExtTest.ComputerScience.KleisliTripleMonad

open CategoryTheory

/-- The inverse from `CategoryTheory.kleisliTriple_monad_correspondence` at `Type 0`,
extracted once so that the tests below can name it. -/
private noncomputable def testOfMonad : Monad (Type 0) → KleisliTriple (Type 0) :=
  (kleisliTriple_monad_correspondence (Type 0)).choose

/-- On the option monad, `testOfMonad` preserves the object map at `Bool`: the triple of
`Option` sends `Bool` to `Option Bool`. -/
example : (testOfMonad (ofTypeMonad Option)).obj Bool = Option Bool := by
  obtain ⟨_, _, hO, _, _⟩ := (kleisliTriple_monad_correspondence (Type 0)).choose_spec
  exact hO _ _

/-- Right inverse on the option monad: turning `Option` into a triple and back gives the
same monad. -/
example : (testOfMonad (ofTypeMonad Option)).toMonad = ofTypeMonad Option := by
  obtain ⟨_, hR, _, _, _⟩ := (kleisliTriple_monad_correspondence (Type 0)).choose_spec
  exact hR _

/-- The round trip preserves the object map: going from `Option` to its triple and back to
a monad still sends `Bool` to `Option Bool`. -/
example : (testOfMonad (ofTypeMonad Option)).toMonad.toFunctor.obj Bool = Option Bool :=
  congrArg (fun N : Monad (Type 0) => N.toFunctor.obj Bool)
    ((kleisliTriple_monad_correspondence (Type 0)).choose_spec.2.1 (ofTypeMonad Option))

/-- Left inverse on the triple of the option monad: turning the triple back into a monad
and then into a triple again recovers it. -/
example : testOfMonad ((testOfMonad (ofTypeMonad Option)).toMonad) =
    testOfMonad (ofTypeMonad Option) := by
  obtain ⟨hL, _, _, _, _⟩ := (kleisliTriple_monad_correspondence (Type 0)).choose_spec
  exact hL _

/-- On the option monad, `testOfMonad` has unit `pure` at `Bool`. -/
example : HEq ((testOfMonad (ofTypeMonad Option)).unit Bool)
    (TypeCat.ofHom (pure : Bool → Option Bool)) := by
  obtain ⟨_, _, _, hU, _⟩ := (kleisliTriple_monad_correspondence (Type 0)).choose_spec
  exact HEq.trans (hU _ _) (ofTypeMonad_η_app Option Bool).heq

/-- On the option monad, extending the unit at `Bool` is the identity on `Option Bool`,
through the extension formula and the monad right unit law. -/
example : HEq ((testOfMonad (ofTypeMonad Option)).extend
      ((testOfMonad (ofTypeMonad Option)).unit Bool)) (𝟙 (Option Bool)) := by
  obtain ⟨_, _, _, hU, hE⟩ := (kleisliTriple_monad_correspondence (Type 0)).choose_spec
  exact HEq.trans (hE _ _ _ (hU _ _)) ((ofTypeMonad Option).right_unit Bool).heq

end MathlibExtTest.ComputerScience.KleisliTripleMonad
