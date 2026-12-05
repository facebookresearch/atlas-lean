/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Monad.MixedDistributiveLawBaseChange
public import Mathlib.CategoryTheory.Types.Basic

/-!
# The writer–environment mixed distributive law

Shared fixtures for the tests of mixed distributive laws: the non-idempotent writer monad `ℕ × -`
and environment comonad `Bool × -` on `Type`, with the coordinate-swap mixed law
`(n, (e, x)) ↦ (e, (n, x))`; the natural numbers colored by `Bool` as an algebra, a coalgebra and
a compatible pair; and two base changes of the law along the identity functor, one doubling the
writer effect and one flipping the environment.
-/

@[expose] public section

open CategoryTheory

namespace MathlibExtTest.CategoryTheory.Monad.WriterEnvironmentFixture

/-- The endofunctor `ℕ × -` of `Type`, acting on the second coordinate. -/
def writerFunctor : Type ⥤ Type where
  obj X := ℕ × X
  map f := ↾fun p => (p.1, f p.2)

/-- The writer monad on `ℕ × -`, with unit `x ↦ (0, x)` and multiplication
`(n, (m, x)) ↦ (n + m, x)`. -/
def writerMonad : Monad Type where
  toFunctor := writerFunctor
  η :=
    { app X := ↾fun x => (0, x)
      naturality _ _ f := by ext x; rfl }
  μ :=
    { app X := ↾fun p => (p.1 + p.2.1, p.2.2)
      naturality _ _ f := by ext x; rfl }
  assoc X := by
    ext p
    rcases p with ⟨n, m, k, x⟩
    change (n + (m + k), x) = ((n + m) + k, x)
    rw [Nat.add_assoc]
  left_unit X := by
    ext p
    rcases p with ⟨n, x⟩
    change (0 + n, x) = (n, x)
    rw [Nat.zero_add]
  right_unit X := by
    ext p
    rcases p with ⟨n, x⟩
    change (n + 0, x) = (n, x)
    rw [Nat.add_zero]

/-- The endofunctor `Bool × -` of `Type`, acting on the second coordinate. -/
def environmentFunctor : Type ⥤ Type where
  obj X := Bool × X
  map f := ↾fun p => (p.1, f p.2)

/-- The environment comonad on `Bool × -`, with counit `(e, x) ↦ x` and comultiplication
`(e, x) ↦ (e, (e, x))`. -/
def environmentComonad : Comonad Type where
  toFunctor := environmentFunctor
  ε :=
    { app X := ↾fun p => p.2
      naturality _ _ f := by ext x; rfl }
  δ :=
    { app X := ↾fun p => (p.1, p)
      naturality _ _ f := by ext x; rfl }
  coassoc X := by ext p; rfl
  left_counit X := by ext p; rfl
  right_counit X := by ext p; rfl

/-- The coordinate-swap mixed distributive law `(n, (e, x)) ↦ (e, (n, x))` of the writer monad
over the environment comonad. -/
def writerEnvironmentLaw : MixedDistributiveLaw writerMonad environmentComonad where
  app X := ↾fun p => (p.2.1, p.1, p.2.2)
  naturality _ _ f := by ext p; rfl
  app_η X := by ext p; rfl
  app_μ X := by ext p; rfl
  app_ε X := by ext p; rfl
  app_δ X := by ext p; rfl

/-- The natural numbers colored by `Bool`, with the addition action `(n, (m, b)) ↦ (n + m, b)`. -/
def coloredAlgebra : writerMonad.Algebra where
  A := ℕ × Bool
  a := ↾fun p => (p.1 + p.2.1, p.2.2)
  unit := by
    apply ConcreteCategory.hom_ext
    intro p
    rcases p with ⟨n, b⟩
    change (0 + n, b) = (n, b)
    rw [Nat.zero_add]
  assoc := by
    apply ConcreteCategory.hom_ext
    intro p
    rcases p with ⟨n, m, k, b⟩
    change ((n + m) + k, b) = (n + (m + k), b)
    rw [Nat.add_assoc]

/-- The natural numbers colored by `Bool`, with the coaction `(m, b) ↦ (b, (m, b))` reading the
color. -/
def coloredCoalgebra : environmentComonad.Coalgebra where
  A := ℕ × Bool
  a := ↾fun p => (p.2, p)
  counit := by ext p; rfl
  coassoc := by ext p; rfl

/-- The colored natural numbers as a compatible pair: the addition action with the color
coaction, as a coalgebra of the lifted comonad. -/
def coloredBialgebra : writerEnvironmentLaw.liftComonadToAlgebra.Coalgebra where
  A := coloredAlgebra
  a :=
    { f := coloredCoalgebra.a
      h := by ext p; rfl }
  counit := by
    apply Monad.Algebra.Hom.ext
    ext p
    rfl
  coassoc := by
    apply Monad.Algebra.Hom.ext
    ext p
    rfl

/-- Doubling the writer effect, `(n, x) ↦ (2 * n, x)`, as a monad comparison of the writer monad
with itself along the identity functor. -/
def doubleEffect : Monad.EMBaseChange writerMonad writerMonad (𝟭 Type) where
  comparison :=
    { app X := ↾fun p => (2 * p.1, p.2)
      naturality _ _ f := by ext p; rfl }
  unit_app X := by ext p; rfl
  multiplication_app X := by
    ext p
    rcases p with ⟨n, m, x⟩
    change (2 * (n + m), x) = (2 * n + 2 * m, x)
    rw [Nat.mul_add]

/-- The base change of the writer–environment law along the identity functor that doubles the
writer effect and keeps the environment. -/
def doubleBaseChange : writerEnvironmentLaw.BaseChange writerEnvironmentLaw (𝟭 Type) where
  monadBaseChange := doubleEffect
  comonadBaseChange := Comonad.CoEMBaseChange.id environmentComonad
  law_app X := by ext p; rfl

/-- Flipping the environment, `(e, x) ↦ (!e, x)`, as a comonad comparison of the environment
comonad with itself along the identity functor. -/
def flipEnvironment :
    Comonad.CoEMBaseChange environmentComonad environmentComonad (𝟭 Type) where
  comparison :=
    { app X := ↾fun p => (!p.1, p.2)
      naturality _ _ f := by ext p; rfl }
  counit_app X := by ext p; rfl
  comultiplication_app X := by ext p; rfl

/-- The base change of the writer–environment law along the identity functor that keeps the
writer effect and flips the environment. -/
def flipBaseChange : writerEnvironmentLaw.BaseChange writerEnvironmentLaw (𝟭 Type) where
  monadBaseChange := Monad.EMBaseChange.id writerMonad
  comonadBaseChange := flipEnvironment
  law_app X := by ext p; rfl

end MathlibExtTest.CategoryTheory.Monad.WriterEnvironmentFixture
