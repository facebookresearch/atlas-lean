/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import OpenConjectures.NumberTheory.OeisA262824.Statement
public import Mathlib.Tactic.NormNum

@[expose] public section

open OpenConjectures.NumberTheory.OeisA262824

-- Frozen source interface, without assuming the unproved target.
theorem OpenConjecturesTest.NumberTheory.MixedCubicQuarticForms.sourceInterface1 :
    squareCubicCubicTripleUniversality ↔ (∀ n : ℕ, ∃ w x y z : ℕ, n = w ^ 2 + x ^ 3 + 2 * y ^ 3 +
      3 * z ^ 3) := Iff.rfl

theorem OpenConjecturesTest.NumberTheory.MixedCubicQuarticForms.boundaryCheck1 : ∃ w x y z : ℕ, 0
  = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 3 := ⟨0, 0, 0, 0, by norm_num⟩

theorem OpenConjecturesTest.NumberTheory.MixedCubicQuarticForms.boundaryCheck2 : ∃ w x y z : ℕ, 1
  = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 3 := ⟨1, 0, 0, 0, by norm_num⟩

-- Frozen source interface, without assuming the unproved target.
theorem OpenConjecturesTest.NumberTheory.MixedCubicQuarticForms.sourceInterface2 :
    squareTwoCubicsFourfoldCubicUniversality ↔ (∀ n : ℕ, ∃ w x y z : ℕ, n = w ^ 2 + x ^ 3 + 2 * y
      ^ 3 + 4 * z ^ 3) := Iff.rfl

theorem OpenConjecturesTest.NumberTheory.MixedCubicQuarticForms.boundaryCheck3 : ∃ w x y z : ℕ, 0
  = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 4 * z ^ 3 := ⟨0, 0, 0, 0, by norm_num⟩

theorem OpenConjecturesTest.NumberTheory.MixedCubicQuarticForms.boundaryCheck4 : ∃ w x y z : ℕ, 1
  = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 4 * z ^ 3 := ⟨1, 0, 0, 0, by norm_num⟩

-- Frozen source interface, without assuming the unproved target.
theorem OpenConjecturesTest.NumberTheory.MixedCubicQuarticForms.sourceInterface3 :
    squareTwoCubicsFivefoldCubicUniversality ↔ (∀ n : ℕ, ∃ w x y z : ℕ, n = w ^ 2 + x ^ 3 + 2 * y
      ^ 3 + 5 * z ^ 3) := Iff.rfl

theorem OpenConjecturesTest.NumberTheory.MixedCubicQuarticForms.boundaryCheck5 : ∃ w x y z : ℕ, 0
  = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 5 * z ^ 3 := ⟨0, 0, 0, 0, by norm_num⟩

theorem OpenConjecturesTest.NumberTheory.MixedCubicQuarticForms.boundaryCheck6 : ∃ w x y z : ℕ, 1
  = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 5 * z ^ 3 := ⟨1, 0, 0, 0, by norm_num⟩

-- Frozen source interface, without assuming the unproved target.
theorem OpenConjecturesTest.NumberTheory.MixedCubicQuarticForms.sourceInterface4 :
    squareTwoCubicsSixfoldCubicUniversality ↔ (∀ n : ℕ, ∃ w x y z : ℕ, n = w ^ 2 + x ^ 3 + 2 * y ^
      3 + 6 * z ^ 3) := Iff.rfl

theorem OpenConjecturesTest.NumberTheory.MixedCubicQuarticForms.boundaryCheck7 : ∃ w x y z : ℕ, 0
  = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 3 := ⟨0, 0, 0, 0, by norm_num⟩

theorem OpenConjecturesTest.NumberTheory.MixedCubicQuarticForms.boundaryCheck8 : ∃ w x y z : ℕ, 1
  = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 3 := ⟨1, 0, 0, 0, by norm_num⟩

-- Frozen source interface, without assuming the unproved target.
theorem OpenConjecturesTest.NumberTheory.MixedCubicQuarticForms.sourceInterface5 :
    squareTwoCubicsQuarticUniversality ↔ (∀ n : ℕ, ∃ w x y z : ℕ, n = w ^ 2 + x ^ 3 + 2 * y ^ 3 +
      z ^ 4) := Iff.rfl

theorem OpenConjecturesTest.NumberTheory.MixedCubicQuarticForms.boundaryCheck9 : ∃ w x y z : ℕ, 0
  = w ^ 2 + x ^ 3 + 2 * y ^ 3 + z ^ 4 := ⟨0, 0, 0, 0, by norm_num⟩

theorem OpenConjecturesTest.NumberTheory.MixedCubicQuarticForms.boundaryCheck10 : ∃ w x y z : ℕ, 1
  = w ^ 2 + x ^ 3 + 2 * y ^ 3 + z ^ 4 := ⟨1, 0, 0, 0, by norm_num⟩

-- Frozen source interface, without assuming the unproved target.
theorem OpenConjecturesTest.NumberTheory.MixedCubicQuarticForms.sourceInterface6 :
    squareTwoCubicsTripleQuarticUniversality ↔ (∀ n : ℕ, ∃ w x y z : ℕ, n = w ^ 2 + x ^ 3 + 2 * y
      ^ 3 + 3 * z ^ 4) := Iff.rfl

theorem OpenConjecturesTest.NumberTheory.MixedCubicQuarticForms.boundaryCheck11 : ∃ w x y z : ℕ, 0
  = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 := ⟨0, 0, 0, 0, by norm_num⟩

theorem OpenConjecturesTest.NumberTheory.MixedCubicQuarticForms.boundaryCheck12 : ∃ w x y z : ℕ, 1
  = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 := ⟨1, 0, 0, 0, by norm_num⟩

-- Frozen source interface, without assuming the unproved target.
theorem OpenConjecturesTest.NumberTheory.MixedCubicQuarticForms.sourceInterface7 :
    squareTwoCubicsSixfoldQuarticUniversality ↔ (∀ n : ℕ, ∃ w x y z : ℕ, n = w ^ 2 + x ^ 3 + 2 * y
      ^ 3 + 6 * z ^ 4) := Iff.rfl

theorem OpenConjecturesTest.NumberTheory.MixedCubicQuarticForms.boundaryCheck13 : ∃ w x y z : ℕ, 0
  = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 := ⟨0, 0, 0, 0, by norm_num⟩

theorem OpenConjecturesTest.NumberTheory.MixedCubicQuarticForms.boundaryCheck14 : ∃ w x y z : ℕ, 1
  = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 := ⟨1, 0, 0, 0, by norm_num⟩

-- Frozen source interface, without assuming the unproved target.
theorem OpenConjecturesTest.NumberTheory.MixedCubicQuarticForms.sourceInterface8 :
    doubleSquareTwoCubicsQuarticUniversality ↔ (∀ n : ℕ, ∃ w x y z : ℕ, n = 2 * w ^ 2 + x ^ 3 + 4
      * y ^ 3 + z ^ 4) := Iff.rfl

theorem OpenConjecturesTest.NumberTheory.MixedCubicQuarticForms.boundaryCheck15 : ∃ w x y z : ℕ, 0
  = 2 * w ^ 2 + x ^ 3 + 4 * y ^ 3 + z ^ 4 := ⟨0, 0, 0, 0, by norm_num⟩

theorem OpenConjecturesTest.NumberTheory.MixedCubicQuarticForms.boundaryCheck16 : ∃ w x y z : ℕ, 1
  = 2 * w ^ 2 + x ^ 3 + 4 * y ^ 3 + z ^ 4 := ⟨0, 1, 0, 0, by norm_num⟩


-- All four coordinates exceed one in this source-form witness.
theorem OpenConjecturesTest.NumberTheory.MixedCubicQuarticForms.nonunitWitness1 :
    ∃ w x y z : ℕ, 52 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 3 :=
  ⟨2, 2, 2, 2, by norm_num⟩

-- All four coordinates exceed one in this source-form witness.
theorem OpenConjecturesTest.NumberTheory.MixedCubicQuarticForms.nonunitWitness2 :
    ∃ w x y z : ℕ, 60 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 4 * z ^ 3 :=
  ⟨2, 2, 2, 2, by norm_num⟩

-- All four coordinates exceed one in this source-form witness.
theorem OpenConjecturesTest.NumberTheory.MixedCubicQuarticForms.nonunitWitness3 :
    ∃ w x y z : ℕ, 68 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 5 * z ^ 3 :=
  ⟨2, 2, 2, 2, by norm_num⟩

-- All four coordinates exceed one in this source-form witness.
theorem OpenConjecturesTest.NumberTheory.MixedCubicQuarticForms.nonunitWitness4 :
    ∃ w x y z : ℕ, 76 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 3 :=
  ⟨2, 2, 2, 2, by norm_num⟩

-- All four coordinates exceed one in this source-form witness.
theorem OpenConjecturesTest.NumberTheory.MixedCubicQuarticForms.nonunitWitness5 :
    ∃ w x y z : ℕ, 44 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + z ^ 4 :=
  ⟨2, 2, 2, 2, by norm_num⟩

-- All four coordinates exceed one in this source-form witness.
theorem OpenConjecturesTest.NumberTheory.MixedCubicQuarticForms.nonunitWitness6 :
    ∃ w x y z : ℕ, 76 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨2, 2, 2, 2, by norm_num⟩

-- All four coordinates exceed one in this source-form witness.
theorem OpenConjecturesTest.NumberTheory.MixedCubicQuarticForms.nonunitWitness7 :
    ∃ w x y z : ℕ, 124 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4 :=
  ⟨2, 2, 2, 2, by norm_num⟩

-- All four coordinates exceed one in this source-form witness.
theorem OpenConjecturesTest.NumberTheory.MixedCubicQuarticForms.nonunitWitness8 :
    ∃ w x y z : ℕ, 64 = 2 * w ^ 2 + x ^ 3 + 4 * y ^ 3 + z ^ 4 :=
  ⟨2, 2, 2, 2, by norm_num⟩
