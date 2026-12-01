/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/

module

public import MathlibExt.CategoryTheory.Monad.ClassifyingBundle
public import MathlibExt.CategoryTheory.Monad.TensorMonadNaturality
public import Mathlib.CategoryTheory.Monoidal.Types.Basic

/-!
# Nonidentity tensor-monad maps and a nonconstant classifying bar

Natural-number addition is an internal monoid in cartesian types. Doubling its elements
induces a nonidentity tensor-monad map and restricted regular-module map. The point action
gives a classifying bar whose degree-one object still carries a natural-number label. Its
map from the universal bar erases only the outer label, rather than augmenting to a constant
simplicial object.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Monad

namespace MathlibExtTest.CategoryTheory.Monad.TensorMonadBundleClients

local instance natAddition : MonObj (C := Type) ℕ where
  one := ↾fun _ => 0
  mul := ↾fun p => p.1 + p.2
  one_mul := by ext p; exact Nat.zero_add p.2
  mul_one := by ext p; exact Nat.add_zero p.1
  mul_assoc := by ext p; exact Nat.add_assoc p.1.1 p.1.2 p.2

local instance pointModule : ModObj ℕ PUnit where
  smul := ↾fun _ => PUnit.unit
  one_smul := by ext p <;> exact Subsingleton.elim _ _
  mul_smul := by ext p <;> exact Subsingleton.elim _ _

/-- Doubling is a nonidentity internal monoid endomorphism. -/
def double : Mon.mk ℕ ⟶ Mon.mk ℕ :=
  Mon.Hom.mk' (↾fun n => 2 * n)
    (by ext p; rfl)
    (by ext p; exact Nat.mul_add 2 p.1 p.2)

example : (tensorMonadHom double).app Bool (5, true) = (10, true) := rfl
example : (tensorMonadRegularRightModuleHom double).f.app Bool (5, true) =
    (10, true) := rfl
example : (tensorMonadRegularRightModuleHom double).f.app Bool (1, true) ≠
    (1, true) := by
  change ((2, true) : ℕ × Bool) ≠ (1, true)
  decide

/-- The right action on the point is its projection. -/
def ract : PUnit ⊗ ℕ ⟶ PUnit := ↾Prod.fst

lemma pointOne : (PUnit ◁ MonObj.one) ≫ ract = (ρ_ PUnit).hom :=
  by ext p <;> exact Subsingleton.elim _ _

lemma pointAssoc : (α_ PUnit ℕ ℕ).hom ≫ (PUnit ◁ MonObj.mul) ≫ ract =
    (ract ▷ ℕ) ≫ ract :=
  by ext p <;> exact Subsingleton.elim _ _

/-- The compatible right-module map to the point. -/
def aug : ℕ ⟶ PUnit := ↾fun _ => PUnit.unit

lemma pointAug : (aug ▷ ℕ) ≫ ract = MonObj.mul ≫ aug :=
  by ext p <;> exact Subsingleton.elim _ _

/-- The actual universal-to-classifying simplicial bar map. -/
abbrev bundle := universalBundle ℕ PUnit ract pointOne pointAssoc aug pointAug

/-- The unique discrete indexing point. -/
abbrev point : Discrete PUnit.{1} := Discrete.mk PUnit.unit

example :
    ((classifyingBar ℕ PUnit ract pointOne pointAssoc).obj
      (Opposite.op (SimplexCategory.mk 1))).obj point = (PUnit × (ℕ × PUnit)) := rfl

example :
    (bundle.app (Opposite.op (SimplexCategory.mk 1))).app point
      (3, 5, PUnit.unit) = (PUnit.unit, 5, PUnit.unit) := rfl

example :
    (bundle.app (Opposite.op (SimplexCategory.mk 1))).app point (0, 3, PUnit.unit) ≠
      (bundle.app (Opposite.op (SimplexCategory.mk 1))).app point (0, 5, PUnit.unit) := by
  change (PUnit.unit, 3, PUnit.unit) ≠
    ((PUnit.unit, 5, PUnit.unit) : PUnit × (ℕ × PUnit))
  decide

example :
    ((universalBar ℕ PUnit).map (SimplexCategory.δ (0 : Fin 2)).op).app point
      (3, 5, PUnit.unit) = (8, PUnit.unit) := by
  rw [universalBar_d0]
  rfl

example :
    ((universalBar ℕ PUnit).map (SimplexCategory.δ (Fin.last 1)).op).app point
      (3, 5, PUnit.unit) = (3, PUnit.unit) := by
  rw [universalBar_dLast]
  rfl

end MathlibExtTest.CategoryTheory.Monad.TensorMonadBundleClients
