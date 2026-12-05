/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.MarkovChain.AbsorptionDerivative
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the differentiability of absorption probabilities

* The determinant of `t ↦ !![t, 1; 0, t]` is differentiable (`Matrix.differentiableAt_det`).
* The biased gambler's ruin on `{0, 1, 2}`, where `0` and `2` absorb and from `1` the chain moves
  to `2` with probability `t` and to `0` with probability `1 - t`: from `1` it is absorbed at `2`
  with probability `t`, and the equations of `Matrix.hasDerivAt_limUnder_pow_apply` give the
  derivative `1` of this absorption probability at `t = 1 / 2`.
-/

namespace MathlibExtTest.Probability.MarkovChain.AbsorptionDerivative

open Filter Topology Matrix

example (t₀ : ℝ) :
    DifferentiableAt ℝ (fun t : ℝ => (!![t, 1; 0, t] : Matrix (Fin 2) (Fin 2) ℝ).det) t₀ := by
  refine differentiableAt_det fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp

-- The biased gambler's ruin on `{0, 1, 2}`.
private noncomputable def biasedRuin (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0; 1 - t, 0, t; 0, 0, 1]

private noncomputable def biasedRuinDeriv : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 0, 0; -1, 0, 1; 0, 0, 0]

private theorem biasedRuin_good {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    biasedRuin t ∈ rowStochastic ℝ (Fin 3) ∧
      (∀ b ∈ ({0, 2} : Set (Fin 3)), biasedRuin t b b = 1) ∧
      ∀ x ∉ ({0, 2} : Set (Fin 3)), ∃ n, ∃ b ∈ ({0, 2} : Set (Fin 3)),
        0 < (biasedRuin t ^ n) x b := by
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_rowStochastic_iff_sum]
    refine ⟨fun i j => ?_, fun i => ?_⟩
    · fin_cases i <;> fin_cases j <;> norm_num [biasedRuin] <;> linarith
    · fin_cases i <;> norm_num [biasedRuin, Fin.sum_univ_three]
  · rintro b (rfl | rfl) <;> norm_num [biasedRuin]
  · intro x hx
    have hx1 : x = 1 := by
      fin_cases x <;> simp_all
    subst hx1
    exact ⟨1, 2, by simp, by simpa [biasedRuin] using ht0⟩

-- The probability of absorption at `2` from `1` has derivative `1` at `t = 1 / 2`.
example : HasDerivAt (fun t => limUnder atTop fun n => (biasedRuin t ^ n) 1 2) 1 (1 / 2) := by
  have hev : ∀ᶠ t in 𝓝 (1 / 2 : ℝ), biasedRuin t ∈ rowStochastic ℝ (Fin 3) ∧
      (∀ b ∈ ({0, 2} : Set (Fin 3)), biasedRuin t b b = 1) ∧
      ∀ x ∉ ({0, 2} : Set (Fin 3)), ∃ n, ∃ b ∈ ({0, 2} : Set (Fin 3)),
        0 < (biasedRuin t ^ n) x b := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)]
      with t ht
    exact biasedRuin_good ht.1 ht.2
  have hP' : ∀ x y, HasDerivAt (fun t => biasedRuin t x y) (biasedRuinDeriv x y) (1 / 2) := by
    intro x y
    fin_cases x <;> fin_cases y <;>
      simp [biasedRuin, biasedRuinDeriv, hasDerivAt_const, hasDerivAt_id']
    have h := (hasDerivAt_id (1 / 2 : ℝ)).const_sub 1
    simpa using h
  obtain ⟨h', hd, hB, heq⟩ := hasDerivAt_limUnder_pow_apply (z := 2) (by simp) hev hP'
  have hgood := biasedRuin_good (t := 1 / 2) (by norm_num) (by norm_num)
  have h0 : (limUnder atTop fun n => (biasedRuin (1 / 2) ^ n) 0 2) = 0 :=
    limUnder_pow_apply_eq_zero_of_absorbing hgood.1 (by norm_num [biasedRuin]) (by decide)
  have h2 : (limUnder atTop fun n => (biasedRuin (1 / 2) ^ n) 2 2) = 1 :=
    limUnder_pow_apply_self_of_absorbing hgood.1 (by norm_num [biasedRuin])
  have h'1 : h' 1 = 1 := by
    have := heq 1 (by simp)
    rw [Fin.sum_univ_three, Fin.sum_univ_three, h0, h2, hB 0 (by simp), hB 2 (by simp)] at this
    norm_num [biasedRuin, biasedRuinDeriv] at this
    exact this
  simpa [h'1] using hd 1

end MathlibExtTest.Probability.MarkovChain.AbsorptionDerivative
