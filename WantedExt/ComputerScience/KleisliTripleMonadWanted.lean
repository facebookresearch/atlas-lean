/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.CategoryTheory.Monad.KleisliTriple

/-!
# Kleisli triples correspond to monads

Over any category, Kleisli triples are in one-to-one correspondence with monads.
The forward map is `CategoryTheory.KleisliTriple.toMonad`; its inverse sends a monad
to the triple with the same object map and unit and with extension `f* = T.map f ≫ μ`.
-/

@[expose] public section

namespace CategoryTheory

universe v u

/-- **Kleisli triples correspond to monads.** Over any category `C`, the forward construction
`KleisliTriple.toMonad` — sending a triple `(T, η, (-)*)` to the monad with arrow map
`f ↦ (f ≫ η)*` and multiplication `(𝟙 (T.obj X))*` — has a two-sided inverse `ofMonad`:
every monad `(T, η, μ)` arises uniquely as the image of the triple with the same object map,
unit `η`, and extension `f* = T.map f ≫ μ` for `f : X ⟶ T.obj Y`.

Source: Eugenio Moggi, *Notions of computation and monads*, Information and Computation
93(1):55–92 (1991), Section 1, Definition 1.5 and Proposition 1.6,
<https://doi.org/10.1016/0890-5401(91)90052-4>. -/
theorem_wanted kleisliTriple_monad_correspondence (C : Type u) [Category.{v} C] :
    ∃ (ofMonad : Monad C → KleisliTriple C),
      Function.LeftInverse ofMonad (KleisliTriple.toMonad (C := C)) ∧
      Function.RightInverse ofMonad (KleisliTriple.toMonad (C := C)) ∧
      (∀ (M : Monad C) (X : C), (ofMonad M).obj X = M.toFunctor.obj X) ∧
      (∀ (M : Monad C) (X : C), HEq ((ofMonad M).unit X) (M.η.app X)) ∧
      ∀ (M : Monad C) {X Y : C} (f : X ⟶ (ofMonad M).obj Y)
        (g : X ⟶ M.toFunctor.obj Y), HEq f g →
        HEq ((ofMonad M).extend f) (M.toFunctor.map g ≫ M.μ.app Y)

end CategoryTheory
