/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ConstructibleDegree
import Mathlib.NumberTheory.Real.Irrational

/-! # Tests for the degree of constructible real numbers -/

open MathlibExt.NumberTheory.GaussWantzelWanted.NumberTheory.GaussWantzel
open IntermediateField Module Polynomial
open scoped IntermediateField

-- Rational data already lie in the bottom intermediate field.
example : IsAlgebraic ℚ ((3 : ℚ) : ℝ) ∧ finrank ℚ ℚ⟮((3 : ℚ) : ℝ)⟯ = 1 := by
  have hbot : ℚ⟮((3 : ℚ) : ℝ)⟯ = ⊥ :=
    bot_unique (adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr (algebraMap_mem _ 3)))
  exact ⟨(isIntegral_algebraMap (x := (3 : ℚ))).isAlgebraic,
    hbot ▸ IntermediateField.finrank_bot⟩

-- The polynomial X² - 2 certifies algebraicity and bounds the degree from above.
-- Irrationality rules out degree one independently of the constructibility theorem.
example : IsAlgebraic ℚ (Real.sqrt 2) ∧ finrank ℚ ℚ⟮Real.sqrt 2⟯ = 2 := by
  let p : ℚ[X] := X ^ 2 - C 2
  have hp : p.Monic := monic_X_pow_sub_C 2 (by decide)
  have hr : aeval (Real.sqrt 2) p = 0 := by simp [p]
  have hi : IsIntegral ℚ (Real.sqrt 2) := ⟨p, hp, hr⟩
  refine ⟨hi.isAlgebraic, ?_⟩
  have hd : p.natDegree = 2 := natDegree_X_pow_sub_C 2
  have hle : finrank ℚ ℚ⟮Real.sqrt 2⟯ ≤ 2 := by
    rw [IntermediateField.adjoin.finrank hi, ← hd]
    exact natDegree_le_of_dvd (minpoly.dvd ℚ _ hr) hp.ne_zero
  have hpos : 0 < finrank ℚ ℚ⟮Real.sqrt 2⟯ := by
    rw [IntermediateField.adjoin.finrank hi]
    exact minpoly.natDegree_pos hi
  have hne : finrank ℚ ℚ⟮Real.sqrt 2⟯ ≠ 1 := by
    intro h
    have hmem := mem_adjoin_simple_self ℚ (Real.sqrt 2)
    rw [finrank_eq_one_iff.mp h, mem_bot] at hmem
    exact irrational_sqrt_two hmem
  omega

-- Client: the base and square-root constructors make √2 constructible.
example : IsAlgebraic ℚ (Real.sqrt 2) ∧ ∃ k : ℕ, finrank ℚ ℚ⟮Real.sqrt 2⟯ = 2 ^ k := by
  have htwo : IsConstructible (2 : ℝ) := by simpa using IsConstructible.base 2
  exact htwo.sqrt.isAlgebraic_and_finrank_adjoin
