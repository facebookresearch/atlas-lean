/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Tactic.TypeStar

/-!
# Basic rewriting lemmas for the saturated extended stack modules

Two rewriting lemmas for `if` expressions with a decided condition, used throughout the modules
on saturated extended 2-regular simple stacks.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacksExtended

/-- An `if` with a true condition is its first branch. -/
theorem ite_of_pos {α : Type*} {c : Prop} [Decidable c] (h : c) (a b : α) :
    (if c then a else b) = a := by
  simp [h]

/-- An `if` with a false condition is its second branch. -/
theorem ite_of_neg {α : Type*} {c : Prop} [Decidable c] (h : ¬c) (a b : α) :
    (if c then a else b) = b := by
  simp [h]

end Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacksExtended
