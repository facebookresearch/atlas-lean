/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.IncentiveProcess
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FunProp
import Mathlib.Topology.Algebra.Ring.Real

/-!
# Tests for `Domains.Biology.Dynamics.IncentiveProcess`

* For the neutral incentive `φ(x) = x` and the mutation matrix with rate `μ = 1/10`, the
  reproduction probabilities at `(x, 1 - x)` are `(9x/10 + (1 - x)/10, x/10 + 9(1 - x)/10)`. The
  state `(1, 1)` of a population of `N = 2` is an ISS candidate, so the expected next state is the
  state itself for both processes and every divergence vanishes; at the state `(2, 0)` the expected
  next state of the incentive process is `(19/20, 1/20)`.
* These reproduction probabilities meet the hypotheses of
  `abs_reproductionProb_sub_lt_of_isStationary`.
* In the example of `isStationary_lt_and_divergence_lt`, the state `(3, 9)` is not a local
  minimum of `D̂_0(E(ā), ā)` among the states `(2, 10)`, `(3, 9)` and `(4, 8)`.
-/

namespace DomainsTest.Biology.Dynamics.IncentiveProcess

open Finset Domains.Biology.Dynamics.IncentiveProcess

-- The mutation matrix with rate `1/10`.
private noncomputable def M : Matrix (Fin 2) (Fin 2) ℝ := !![9 / 10, 1 / 10; 1 / 10, 9 / 10]

private theorem reproductionProb_neutral (x : ℝ) :
    reproductionProb (fun y => y) M ![x, 1 - x] 0 = 9 / 10 * x + 1 / 10 * (1 - x) ∧
      reproductionProb (fun y => y) M ![x, 1 - x] 1 = 1 / 10 * x + 9 / 10 * (1 - x) := by
  simp only [reproductionProb, M, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
  constructor <;> ring

private theorem popDist_two_one_one : popDist 2 (![1, 1] : Fin 2 → ℕ) = ![1 / 2, 1 - 1 / 2] := by
  funext i
  fin_cases i <;> norm_num [popDist]

private theorem popDist_two_two_zero : popDist 2 (![2, 0] : Fin 2 → ℕ) = ![1, 1 - 1] := by
  funext i
  fin_cases i <;> norm_num [popDist]

private theorem mem_one_one : (![1, 1] : Fin 2 → ℕ) ∈ piAntidiag univ 2 := by
  simp [mem_piAntidiag, Fin.sum_univ_two]

private theorem mem_two_zero : (![2, 0] : Fin 2 → ℕ) ∈ piAntidiag univ 2 := by
  simp [mem_piAntidiag, Fin.sum_univ_two]

private theorem sum_neutral (x : ℝ) : ∑ i, reproductionProb (fun y => y) M ![x, 1 - x] i = 1 := by
  rw [Fin.sum_univ_two, (reproductionProb_neutral x).1, (reproductionProb_neutral x).2]
  ring

-- The state `(1, 1)` is an ISS candidate.
example : popDist 2 (![1, 1] : Fin 2 → ℕ) =
    reproductionProb (fun y => y) M (popDist 2 ![1, 1]) := by
  rw [popDist_two_one_one]
  funext i
  fin_cases i
  · simp only [Fin.zero_eta, Matrix.cons_val_zero]
    rw [(reproductionProb_neutral _).1]
    norm_num
  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [(reproductionProb_neutral _).2]
    norm_num

-- So the expected next state of both processes is the state itself, and every divergence vanishes.
example : expectedDist (incentiveKernel (reproductionProb (fun y => y) M) 2) 2 ![1, 1] =
      popDist 2 ![1, 1] ∧
    ∀ d ∈ Set.Icc (0 : ℝ) 1, divergence d
      (expectedDist (wrightFisherKernel (reproductionProb (fun y => y) M) 2) 2 ![1, 1])
      (popDist 2 ![1, 1]) = 0 := by
  have hp : ∑ i, reproductionProb (fun y => y) M (popDist 2 (![1, 1] : Fin 2 → ℕ)) i = 1 := by
    rw [popDist_two_one_one]
    exact sum_neutral _
  have hiss : popDist 2 (![1, 1] : Fin 2 → ℕ) =
      reproductionProb (fun y => y) M (popDist 2 ![1, 1]) := by
    rw [popDist_two_one_one]
    funext i
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]
      rw [(reproductionProb_neutral _).1]
      norm_num
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [(reproductionProb_neutral _).2]
      norm_num
  obtain ⟨-, hinc, -, hwf⟩ := tfae_expectedDist (by norm_num) mem_one_one hp
  exact ⟨(hinc.out 1 2).1 hiss, (hwf.out 1 3).1 hiss⟩

-- At the state `(2, 0)` the expected next state of the incentive process is `(19/20, 1/20)`.
example : expectedDist (incentiveKernel (reproductionProb (fun y => y) M) 2) 2 ![2, 0] =
    ![19 / 20, 1 / 20] := by
  have hp : ∑ i, reproductionProb (fun y => y) M (popDist 2 (![2, 0] : Fin 2 → ℕ)) i = 1 := by
    rw [popDist_two_two_zero]
    exact sum_neutral _
  rw [(tfae_expectedDist (by norm_num) mem_two_zero hp).1, popDist_two_two_zero]
  funext i
  fin_cases i
  · simp only [Fin.zero_eta, Matrix.cons_val_zero]
    rw [(reproductionProb_neutral _).1]
    norm_num
  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [(reproductionProb_neutral _).2]
    norm_num

-- The neutral reproduction probabilities meet the hypotheses of the two-type theorem.
example : ∃ N₀ : ℕ, ∀ N, N₀ < N →
    ∀ s, IsStationary (incentiveKernel (reproductionProb (fun y => y) M) N) N s →
      s ![1, N - 1] ≤ s ![0, N] →
        ∀ i, |reproductionProb (fun y => y) M (popDist N ![0, N]) i - popDist N ![0, N] i| <
          1 / 10 := by
  obtain ⟨N₀, h⟩ :=
    abs_reproductionProb_sub_lt_of_isStationary (p := reproductionProb (fun y => y) M)
    (fun x _ => sum_neutral x)
    (by
      have e : (fun x => reproductionProb (fun y => y) M ![x, 1 - x] 0) =
          fun x => 9 / 10 * x + 1 / 10 * (1 - x) := funext fun x => (reproductionProb_neutral x).1
      rw [e]
      exact Continuous.continuousOn (by fun_prop))
    (fun x ⟨h0, h1⟩ => by
      rw [(reproductionProb_neutral x).1]
      constructor <;> nlinarith)
    (by norm_num : (0 : ℝ) < 1 / 10)
  exact ⟨N₀, fun N hN s hs => (h N hN s hs).2.1⟩

-- In the example, `(3, 9)` is not a local minimum of `D̂_0(E(ā), ā)`.
example : ¬ (divergence 0
      (expectedDist (incentiveKernel (reproductionProb (fun x i => x i * Matrix.mulVec
        !![1, 2; 3, 1] x i) !![999 / 1000, 1 / 1000; 1 / 1000, 999 / 1000]) 12) 12 ![3, 9])
      (popDist 12 ![3, 9]) ≤
    divergence 0
      (expectedDist (incentiveKernel (reproductionProb (fun x i => x i * Matrix.mulVec
        !![1, 2; 3, 1] x i) !![999 / 1000, 1 / 1000; 1 / 1000, 999 / 1000]) 12) 12 ![4, 8])
      (popDist 12 ![4, 8])) := by
  obtain ⟨⟨s, hs⟩, h⟩ := isStationary_lt_and_divergence_lt
  exact not_le.2 (h s hs).2.2

end DomainsTest.Biology.Dynamics.IncentiveProcess
