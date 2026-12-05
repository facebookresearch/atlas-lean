/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.AutomatedReasoning.WordEquationsWithLength.RestrictedWordEquations

/-! # Tests for restricted word equations -/

namespace Cslib.AutomatedReasoning.StringConstraints.WordEq

private abbrev Eqn := WordEq Char (Fin 3)
private abbrev Symbol := Char ⊕ Fin 3
private def x : Symbol := .inr 0
private def y : Symbol := .inr 1
private def z : Symbol := .inr 2
private def a : Symbol := .inl 'a'
private def b : Symbol := .inl 'b'

private def strict : Eqn := ⟨[x, a, y, z, b], [x, a, y, b, z]⟩
private def extra : Eqn := ⟨[x, a], [x, y]⟩
private def inverted : Eqn := ⟨[x, a, z, y, b], [x, a, y, b, z]⟩
private def repeated : Eqn := ⟨[x, a, b, x], [y, b, a, y]⟩
private def triple : Eqn := ⟨[x, x], [x]⟩
private def interrupted : Eqn := ⟨[], [x, a, y, b, x]⟩
private def constants : Eqn := ⟨[a, a, a], []⟩

example : strict.IsStrictlyRegularOrdered := by decide +kernel
example : extra.IsRegularOrdered ∧ ¬ extra.IsStrictlyRegularOrdered := by decide +kernel
example : inverted.IsRegular ∧ ¬ inverted.IsRegularOrdered := by decide +kernel
example : repeated.IsQuadratic ∧ ¬ repeated.IsRegular := by decide +kernel
example : ¬ triple.IsQuadratic ∧ triple.IsOneVariable := by decide +kernel
example : repeated.IsNonCross ∧ ¬ repeated.IsOneVariable := by decide +kernel
example : interrupted.IsQuadratic ∧ ¬ interrupted.IsNonCross := by decide +kernel
example : constants.IsStrictlyRegularOrdered ∧ constants.IsOneVariable := by decide +kernel

-- A sole shared variable can have different absolute positions on the two sides.
example : (⟨[y, x], [x, z]⟩ : Eqn).IsRegularOrdered := by decide +kernel
-- Constants are ignored, but a distinct variable between repetitions is not.
example : (⟨[x, a, a, x], [x, b, x]⟩ : Eqn).IsNonCross := by decide +kernel
example : ¬ (⟨[x, a, y, x], []⟩ : Eqn).IsNonCross := by decide +kernel
-- Separators across the equation are irrelevant: non-cross is checked side by side.
example : (⟨[y, x], [y]⟩ : Eqn).IsNonCross := by decide +kernel
-- Agreement of the projections is not enough in the presence of repetition.
example : ¬ (⟨[x, x], [x, x]⟩ : Eqn).IsRegularOrdered := by decide +kernel
-- Regularity counts each side separately, not the sum or the set of variables.
example : (⟨[x], [x]⟩ : Eqn).IsRegular := by decide +kernel
example : ¬ (⟨[], [x, x]⟩ : Eqn).IsRegular := by decide +kernel
example : sideVariables [y, b, x, a, y] = [1, 0, 1] := by decide +kernel
example : (⟨[z, y, x], [x, a, z]⟩ : Eqn).sharedVariableProjection = [2, 0] :=
  by decide +kernel

-- The two non-cross examples from Day, Manea and Nowotka distinguish
-- a block with three occurrences from an interruption by a whole block.
example : (⟨[a, x, b, a, x, y, a, y, y, b], [a]⟩ : Eqn).IsNonCross := by decide +kernel
example : ¬ (⟨[x, b, y, y, b, x], [a]⟩ : Eqn).IsNonCross := by decide +kernel
-- One-variable counts distinct variables even when all occurrences are on one side.
example : ¬ (⟨[x, a, y], []⟩ : Eqn).IsOneVariable := by decide +kernel

example : ¬ (⟨[x, a, x], [y]⟩ : Eqn).IsRegular := by decide +kernel
example : strict.IsRegularOrdered ∧ ¬ inverted.IsStrictlyRegularOrdered := by decide +kernel
example : ¬ (⟨[x, x], [x, x]⟩ : Eqn).IsStrictlyRegularOrdered := by decide +kernel

end Cslib.AutomatedReasoning.StringConstraints.WordEq
