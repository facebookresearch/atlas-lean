/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.StatisticalMechanics.FermiDiracOccupation

/-! # Finite-mode Fermi–Dirac fixtures -/

open Chemistry.FiniteEnsembles Real WantedExt.Physics

private noncomputable def energy : Fin 2 → ℝ := twoLevelEnergy (log 3)

private noncomputable def grandEnergy (μ : ℝ) (n : Fin 2 → Fin 2) : ℝ :=
  (∑ k, ((n k : ℕ) : ℝ) * energy k) - μ * ∑ k, ((n k : ℕ) : ℝ)

private lemma occupation_zero : (1 : ℝ) / (exp (energy 0) + 1) = 1 / 2 := by
  norm_num [energy]

private lemma occupation_one : (1 : ℝ) / (exp (energy 1) + 1) = 1 / 4 := by
  rw [energy, twoLevelEnergy_one, exp_log (by norm_num : (0 : ℝ) < 3)]
  norm_num

-- Unequal one-mode marginals and the probability that both modes are occupied.
example :
    (∑ n ∈ Finset.univ.filter (fun n : Fin 2 → Fin 2 => n 0 = 1),
      boltzmannProb (grandEnergy 0) 1 n) = 1 / 2 ∧
    (∑ n ∈ Finset.univ.filter (fun n : Fin 2 → Fin 2 => n 1 = 1),
      boltzmannProb (grandEnergy 0) 1 n) = 1 / 4 ∧
    boltzmannProb (grandEnergy 0) 1 (fun _ => 1) = 1 / 8 := by
  have h := (fermiDirac_occupation energy (β := 1) zero_lt_one 0).2.1
  refine ⟨(h.2 0).trans ?_, (h.2 1).trans ?_, (h.1 (fun _ => 1)).trans ?_⟩
  · simpa only [sub_zero, one_mul] using occupation_zero
  · simpa only [sub_zero, one_mul] using occupation_one
  · simp only [Fin.prod_univ_two, sub_zero, one_mul, occupation_zero, occupation_one]
    norm_num

-- At β = 1 the count agrees with the μ derivative of the log partition function.
example :
    (∑ n, boltzmannProb (grandEnergy 0) 1 n * ∑ k, ((n k : ℕ) : ℝ)) = 3 / 4 ∧
    deriv (fun m => log (partitionFunction (grandEnergy m) 1)) 0 = 3 / 4 := by
  have h := (fermiDirac_occupation energy (β := 1) zero_lt_one 0).2.2.1
  have hsum : (∑ k, (1 : ℝ) / (exp (1 * (energy k - 0)) + 1)) = 3 / 4 := by
    simp only [Fin.sum_univ_two, sub_zero, one_mul, occupation_zero, occupation_one]
    norm_num
  have hder := h.2.1
  rw [inv_one, one_mul] at hder
  exact ⟨h.1.trans hsum, hder.symm.trans hsum⟩

-- With no modes, the sole configuration has probability one and the mean count is zero.
example (ε : Fin 0 → ℝ) (μ : ℝ) :
    let N : (Fin 0 → Fin 2) → ℝ := fun n => ∑ k, ((n k : ℕ) : ℝ)
    let G : (Fin 0 → Fin 2) → ℝ := fun n => (∑ k, ((n k : ℕ) : ℝ) * ε k) - μ * N n
    partitionFunction G 1 = 1 ∧ boltzmannProb G 1 (fun _ => 0) = 1 ∧
      (∑ n, boltzmannProb G 1 n * N n) = 0 := by
  have h := fermiDirac_occupation ε (β := 1) zero_lt_one μ
  exact ⟨by simpa using h.1, by simpa using h.2.1.1 (fun _ => 0), by simp⟩
