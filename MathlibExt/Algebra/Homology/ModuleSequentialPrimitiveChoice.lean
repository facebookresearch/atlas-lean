/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.SequentialPrimitiveCriterion
public import Mathlib.Algebra.Category.ModuleCat.AB

/-!
# Native module-valued compatible primitive choices

The category of modules over any ring has exact countable products. Thus the
common-cover obstruction and its compatible-family criterion apply without
an extra product-exactness assumption or a cycle-surjectivity premise.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

universe u

namespace HomologicalComplex.ModuleSequentialPrimitiveChoice

variable {R : Type u} [Ring R] (T : ℕᵒᵖ ⥤ CochainComplex (ModuleCat.{u} R) ℤ)
    (n : ℤ) {U : ModuleCat.{u} R}
    (X : (Functor.const ℕᵒᵖ).obj U ⟶ T ⋙ cyclesFunctor (ModuleCat R) (.up ℤ) (n + 1))
    (hX : ∀ m : ℕ, X.app (op m) ≫ (T.obj (op m)).homologyπ (n + 1) = 0)

def obstruction : U ⟶ sequentialLimOne (SequentialPrimitiveDefect.cycleTower T n) :=
  SequentialPrimitiveCriterion.canonicalObstruction T n X hX

/-- Every finite primitive is realized on the SAME native module epimorphic cover. -/
theorem commonProjection_epi : Epi (SequentialCommonPrimitives.projection T n X hX) :=
  inferInstance

/-- Vanishing gives one compatible primitive family after an actual epi refinement. -/
theorem obstruction_zero_iff_compatible : obstruction T n X hX = 0 ↔
    ∃ (V : ModuleCat.{u} R) (q : V ⟶ U) (y : ∀ m : ℕ, V ⟶ (T.obj (op m)).X n),
      Epi q ∧
        (∀ m, y m ≫ (T.obj (op m)).d n (n + 1) =
          q ≫ X.app (op m) ≫ (T.obj (op m)).iCycles (n + 1)) ∧
        (∀ m, y (m + 1) ≫ (SequentialPrimitiveDefect.transition T m).f n = y m) :=
  SequentialPrimitiveCriterion.canonicalObstruction_zero_iff_compatible T n X hX

end HomologicalComplex.ModuleSequentialPrimitiveChoice
