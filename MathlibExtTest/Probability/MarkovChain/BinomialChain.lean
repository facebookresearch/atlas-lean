/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.MarkovChain.BinomialChain
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for binomial chains

* Two individuals with success probabilities `ξ = (0, 3 / 4, 1)`: the chain is absorbing, its row
  from `1` has generating function `(1 / 4 + 3 x / 4)^2`, and its fixation probability increases
  strictly with the initial state. The success probability `3 / 4 = 1 / (1 + 1 / 3)` is that of
  constant selection with fitness ratio `1 / 3`, so Moran's bounds with `γ = α = 1 / 3` both
  apply: `(1 - ρ) / (1 - ρ²) ≤ p(1) ≤ (1 - θ) / (1 - θ²)` with `ρ = e^{-4/3}` and `θ = e^{-4}`.
* The family `ξ t = (0, t, 1)`: near `t = 1 / 2` the chains are absorbing, and the fixation
  probability from `1` has a positive derivative in `t` there; along `ξ t = (0, 1 - t, 1)` it has
  a negative one.
* A boundary probe: without `ξ N = 1` the state `N` need not absorb; for `ξ = (0, 3 / 4, 0)` the
  chain moves from `2` to `0` with probability one.
-/

namespace MathlibExtTest.Probability.MarkovChain.BinomialChain

open Filter Topology Real
open MathlibExt.Probability.BinomialChain

private noncomputable def xiTest : Fin 3 → ℝ := ![0, 3 / 4, 1]

private theorem xiTest_isAbsorbing : IsAbsorbing 2 xiTest where
  zero := by simp [xiTest]
  last := by simp [xiTest, Fin.last]
  interior := fun i hi0 hiN => by
    have : i = 1 := by
      fin_cases i <;> simp_all
    subst this
    norm_num [xiTest]

example (x : ℝ) : ∑ j, matrix 2 xiTest 1 j * x ^ (j : ℕ) = (1 - 3 / 4 + 3 / 4 * x) ^ 2 := by
  simpa [xiTest] using sum_matrix_mul_pow (ξ := xiTest) 1 x

example : StrictMono (fixationProb 2 xiTest) := by
  refine strictMono_fixationProb xiTest_isAbsorbing (Fin.strictMono_iff_lt_succ.mpr fun k => ?_)
  fin_cases k <;> norm_num [xiTest]

-- Moran's lower bound at the state `1`, with `γ = 1 / 3`.
example : (1 - exp (-2 * (1 - 1 / 3)) ^ (1 : ℕ)) / (1 - exp (-2 * (1 - 1 / 3)) ^ 2) ≤
    fixationProb 2 xiTest 1 := by
  refine one_sub_pow_div_le_fixationProb xiTest_isAbsorbing (γ := 1 / 3) (by norm_num)
    (by norm_num) (fun i hi0 hiN => ?_) 1
  have : i = 1 := by
    fin_cases i <;> simp_all
  subst this
  norm_num [xiTest]

-- Moran's upper bound at the state `1`, with `α = 1 / 3`.
example : fixationProb 2 xiTest 1 ≤
    (1 - exp (-2 * (1 - 1 / 3) / (1 / 3)) ^ (1 : ℕ)) /
      (1 - exp (-2 * (1 - 1 / 3) / (1 / 3)) ^ 2) := by
  refine fixationProb_le_one_sub_pow_div xiTest_isAbsorbing (α := 1 / 3) (by norm_num)
    (by norm_num) (fun i hi0 hiN => ?_) 1
  have : i = 1 := by
    fin_cases i <;> simp_all
  subst this
  norm_num [xiTest]

-- Raising the interior success probability raises the fixation probability from `1`.
example : ∃ D, HasDerivAt (fun t => fixationProb 2 ![0, t, 1] 1) D (1 / 2) ∧ 0 < D := by
  have hev : ∀ᶠ t in 𝓝 (1 / 2 : ℝ), IsAbsorbing 2 ![0, t, 1] := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)]
      with t ht
    exact ⟨by simp, by simp [Fin.last], fun i hi0 hiN => by
      have : i = 1 := by
        fin_cases i <;> simp_all
      subst this
      simpa using ht⟩
  have hξ' : ∀ i : Fin 3, HasDerivAt (fun t : ℝ => (![0, t, 1] : Fin 3 → ℝ) i)
      ((![0, 1, 0] : Fin 3 → ℝ) i) (1 / 2) := by
    intro i
    fin_cases i <;> simp [hasDerivAt_const, hasDerivAt_id']
  refine exists_hasDerivAt_fixationProb_pos hev hξ' ?_ (fun k _ _ => ?_) (k₀ := 1) (by simp)
    (by simp) (by simp) (i := 1) (by simp) (by simp)
  · refine (Fin.strictMono_iff_lt_succ.mpr fun k => ?_).monotone
    fin_cases k <;> norm_num
  · fin_cases k <;> simp

-- Lowering the interior success probability lowers the fixation probability from `1`.
example : ∃ D, HasDerivAt (fun t => fixationProb 2 ![0, 1 - t, 1] 1) D (1 / 2) ∧ D < 0 := by
  have hev : ∀ᶠ t in 𝓝 (1 / 2 : ℝ), IsAbsorbing 2 ![0, 1 - t, 1] := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)]
      with t ht
    exact ⟨by simp, by simp [Fin.last], fun i hi0 hiN => by
      have : i = 1 := by
        fin_cases i <;> simp_all
      subst this
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      constructor <;> linarith [ht.1, ht.2]⟩
  have hξ' : ∀ i : Fin 3, HasDerivAt (fun t : ℝ => (![0, 1 - t, 1] : Fin 3 → ℝ) i)
      ((![0, -1, 0] : Fin 3 → ℝ) i) (1 / 2) := by
    intro i
    fin_cases i
    · simpa using hasDerivAt_const (1 / 2 : ℝ) (0 : ℝ)
    · simpa using (hasDerivAt_id (1 / 2 : ℝ)).const_sub 1
    · simpa using hasDerivAt_const (1 / 2 : ℝ) (1 : ℝ)
  refine exists_hasDerivAt_fixationProb_neg hev hξ' ?_ (fun k _ _ => ?_) (k₀ := 1) (by simp)
    (by simp) (by simp) (i := 1) (by simp) (by simp)
  · refine (Fin.strictMono_iff_lt_succ.mpr fun k => ?_).monotone
    fin_cases k <;> norm_num
  · fin_cases k <;> simp

-- Without `ξ N = 1`, the state `N` need not absorb.
example : matrix 2 ![0, 3 / 4, 0] 2 0 = 1 := by
  simp [matrix_apply]

end MathlibExtTest.Probability.MarkovChain.BinomialChain
