/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Foundations.RelationAlgebra.KleeneTests

/-! # Tests for the relational Kleene algebra with tests -/

open scoped Computability KleeneAlgebraWithTests
open KleeneAlgebraWithTests (relational)

-- Negation means complement within the identity. It does not introduce new off-diagonal pairs.
example (P : Set Bool) : (false, true) ∉ (relational Bool).test Pᶜ := by
  intro h
  exact Bool.noConfusion h.1

-- A conditional with a true guard is exactly its first branch.
example (p q : SetRel Bool Bool) : (relational Bool).ifThenElse ⊤ p q = p := by
  rw [KleeneAlgebraWithTests.ifThenElse, (relational Bool).test_top, compl_top,
    (relational Bool).test_bot, one_mul, zero_mul, add_zero]

-- There is one guarded transition from false to true, and at true the guard is false.
example : (false, true) ∈ (relational Bool).whileDo {false} {(false, true)} := by
  change ∃ b, Relation.ReflTransGen _ false b ∧
    (b, true) ∈ Cslib.RelationAlgebra.testSet ({false}ᶜ : Set Bool)
  refine ⟨true, Relation.ReflTransGen.single ?_, ?_⟩
  · exact ⟨false, ⟨rfl, rfl⟩, rfl⟩
  · simp
