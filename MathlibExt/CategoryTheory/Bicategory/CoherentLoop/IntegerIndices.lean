/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import Mathlib.CategoryTheory.Monoidal.Discrete
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.TypeTags.Basic

/-!
# Exact arithmetic projections for integral source arrows

The local source arrows are the discrete multiplicative copy of the integers.
Its multiplication is integer addition and its identity is integer zero.
These names expose the literal source convention without any target action
or source-model comparison hypothesis.
-/

@[expose] public section

namespace CategoryTheory.Bicategory.CoherentLoop

/-- The integer index of a literal arrow of the integral-loop source. -/
def integerLetterIndex (n : Discrete (Multiplicative ℤ)) : ℤ := n.as.toAdd

theorem integerLetterIndex_zero :
    integerLetterIndex (Discrete.mk (Multiplicative.ofAdd 0)) = 0 := rfl

@[simp] theorem integerLetterIndex_one :
    integerLetterIndex (Discrete.mk (Multiplicative.ofAdd 1)) = 1 := rfl

theorem integerLetterIndex_neg_one :
    integerLetterIndex (Discrete.mk (Multiplicative.ofAdd (-1))) = -1 := rfl

/-- The normal-form multiplicative unit arrow has integer index zero. -/
@[simp] theorem integerLetterIndex_unitValue :
    integerLetterIndex (Discrete.mk (1 : Multiplicative ℤ)) = 0 := rfl

/-- The actual inverse positive generator has integer index negative one. -/
@[simp] theorem integerLetterIndex_inverseGenerator :
    integerLetterIndex (Discrete.mk ((Multiplicative.ofAdd 1)⁻¹)) = -1 := rfl

/-- The complete local source identity has integer index zero. -/
@[simp] theorem integerLetterIndex_unit :
    integerLetterIndex (MonoidalCategory.tensorUnit (Discrete (Multiplicative ℤ))) = 0 := rfl

/-- The actual local source composition/tensor has exactly the integer sum index. -/
@[simp] theorem integerLetterIndex_tensor (m n : Discrete (Multiplicative ℤ)) :
    integerLetterIndex (MonoidalCategory.tensorObj m n) = integerLetterIndex m + integerLetterIndex n := rfl

/-- Every actual source track preserves its integer label. -/
theorem integerLetterIndex_of_track {m n : Discrete (Multiplicative ℤ)} (a : m ⟶ n) :
    integerLetterIndex m = integerLetterIndex n :=
  congrArg Multiplicative.toAdd (Discrete.eq_of_hom a)

/-- Equality of integer labels identifies the same literal discrete source arrow. -/
theorem integerLetterIndex_injective : Function.Injective integerLetterIndex := by
  intro m n h
  apply Discrete.ext
  exact h

end CategoryTheory.Bicategory.CoherentLoop
