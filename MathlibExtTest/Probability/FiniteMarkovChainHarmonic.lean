/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.FiniteMarkovChainHarmonic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Regression tests for harmonic vectors -/

open Matrix

namespace MathlibExtTest.Probability.FiniteMarkovChainHarmonic

private def flip : Matrix (Fin 2) (Fin 2) ℝ := fun i j => if i = j then 0 else 1

private lemma flip_stochastic : flip ∈ Matrix.rowStochastic ℝ (Fin 2) := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [flip]
  · intro i
    fin_cases i <;> norm_num [flip, Fin.sum_univ_two]

private lemma flip_sq : flip ^ 2 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [pow_two, Matrix.mul_apply, Fin.sum_univ_two, flip, Matrix.one_apply]

private lemma flip_irreducible : flip.IsIrreducible := by
  rw [Matrix.isIrreducible_iff_exists_pow_pos (A := flip)
    (fun _ _ => Matrix.nonneg_of_mem_rowStochastic flip_stochastic)]
  intro i j
  by_cases h : i = j
  · subst j
    exact ⟨2, by norm_num, by rw [flip_sq, Matrix.one_apply_eq]; norm_num⟩
  · exact ⟨1, by norm_num, by rw [pow_one]; simp [flip, h]⟩

example : flip 0 0 = 0 ∧ flip ^ 2 = 1 := ⟨by simp [flip], flip_sq⟩

-- The chain returns in two steps, not one. Its harmonic vectors are still constant.
example (f : Fin 2 → ℝ) (hf : flip *ᵥ f = f) : f 0 = f 1 := by
  obtain ⟨c, hc⟩ :=
    MathlibExt.Probability.FiniteMarkovChainHarmonic.exists_const_of_mulVec_eq_self
      flip flip_stochastic flip_irreducible f hf
  exact (hc 0).trans (hc 1).symm

-- The original Wanted type has no nonemptiness hypothesis.
example (f : Fin 0 → ℝ) : ∃ c : ℝ, ∀ x, f x = c := by
  let P : Matrix (Fin 0) (Fin 0) ℝ := 1
  have hP : P ∈ Matrix.rowStochastic ℝ (Fin 0) := one_mem _
  have hirr : P.IsIrreducible := by
    rw [Matrix.isIrreducible_iff_exists_pow_pos (A := P)
      (fun _ _ => Matrix.nonneg_of_mem_rowStochastic hP)]
    intro i
    exact i.elim0
  exact MathlibExt.Probability.FiniteMarkovChainHarmonic.exists_const_of_mulVec_eq_self
    P hP hirr f (funext fun i => i.elim0)

end MathlibExtTest.Probability.FiniteMarkovChainHarmonic
