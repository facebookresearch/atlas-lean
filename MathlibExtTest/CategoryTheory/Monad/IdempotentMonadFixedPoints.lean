/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.Monad.IdempotentMonadFixedPoints

open CategoryTheory

namespace IdempotentMonadFixedPointsTests

universe v u

variable {C : Type u} [Category.{v} C] (T : Monad C)

-- Constructing and mapping fixed-object algebras needs no idempotence hypothesis.
example (X : T.FixedPoints) :
    T.η.app X.obj ≫ (T.fixedPointsToAlgebra.obj X).a = 𝟙 X.obj :=
  (T.fixedPointsToAlgebra.obj X).unit

example {X Y : T.FixedPoints} (f : X ⟶ Y) :
    T.map f.hom ≫ (T.fixedPointsToAlgebra.obj Y).a =
      (T.fixedPointsToAlgebra.obj X).a ≫ f.hom :=
  (T.fixedPointsToAlgebra.map f).h

-- The target algebra needs no assumption on its unit.
example {A B : T.Algebra} [IsIso (T.η.app A.A)] (f : A.A ⟶ B.A) :
    T.map f ≫ B.a = A.a ≫ f :=
  (Monad.Algebra.homMkOfUnitIsIso T A B f).h

-- An arbitrary idempotent monad, in independent object and morphism universes,
-- has the native Eilenberg--Moore category as its full category of fixed objects.
example [IsIso T.μ] (A : T.Algebra) :
    A.a = inv (T.η.app (T.algebraToFixedPoints.obj A).obj) :=
  Monad.Algebra.action_eq_inv_unit T A

example [IsIso T.μ] : T.forget.Full := inferInstance

example [IsIso T.μ] : T.algebraEquivalenceFixedPoints.functor.IsEquivalence :=
  inferInstance

end IdempotentMonadFixedPointsTests
