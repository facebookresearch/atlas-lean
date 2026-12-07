/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import Mathlib.Algebra.Homology.ExactSequence
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor

/-!
# Exact coefficient transport of native composable-arrow sequences

An exact additive coefficient functor maps every finite exact sequence to the
actual composite functor sequence. Each native two-arrow short complex is its
ordinary coefficient image, so the proof reuses native short-complex exactness
preservation and the original consecutive-zero equations.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ComposableArrows

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- Exact coefficients preserve the actual finite composable-arrow sequence. -/
theorem Exact.mapCoefficients {n : ℕ} {S : ComposableArrows C n} (hS : S.Exact) :
    (S ⋙ F).Exact where
  toIsComplex :=
    { zero := fun i hi => by
        change F.map (S.map' i (i + 1)) ≫ F.map (S.map' (i + 1) (i + 2)) = 0
        rw [← F.map_comp, hS.toIsComplex.zero i hi, F.map_zero] }
  exact i hi := by
    change ((S.sc hS.toIsComplex i hi).map F).Exact
    exact (hS.exact i hi).map F

end CategoryTheory.ComposableArrows
