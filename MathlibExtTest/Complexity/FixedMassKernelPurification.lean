/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.FixedMassKernelPurification
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset

-- `K = (2, -1)(2, -1)ᵀ`, `f = (1/2, 1/2)`, `k = 1`: here `Kf = (1, -1/2)`, so the ordering
-- condition forces `S = {0}`, and the quadratic value rises from `1/4` to `4`.
example : ∃ S : Finset (Fin 2), S = {0} ∧
    (1 / 4 : ℝ) ≤ ∑ i ∈ S, ∑ j ∈ S, (![![4, -2], ![-2, 1]] : Fin 2 → Fin 2 → ℝ) i j := by
  obtain ⟨S, card, top, quad⟩ := fixed_mass_kernel_purification
    (![![4, -2], ![-2, 1]] : Fin 2 → Fin 2 → ℝ)
    (by intro i j; fin_cases i <;> fin_cases j <;> rfl)
    (fun x => by simp [Fin.sum_univ_two]; nlinarith [sq_nonneg (2 * x 0 - x 1)])
    (fun _ => 1 / 2) (fun _ => ⟨by norm_num, by norm_num⟩) 1 (by simp)
  have hS : S = {0} := by
    obtain ⟨a, rfl⟩ := card_eq_one.mp card
    fin_cases a
    · rfl
    · have := top 1 (mem_singleton_self 1) 0 (by simp)
      simp [Fin.sum_univ_two] at this
  refine ⟨S, hS, ?_⟩
  simp only [Fin.sum_univ_two] at quad
  norm_num at quad
  linarith

-- A tie at the cutoff: with the identity kernel and `f = (1/2, 1/2)`, `Kf` is constant, and
-- either singleton is allowed; its quadratic value `1` is at least `1/2`.
example : ∃ S : Finset (Fin 2), S.card = 1 ∧
    (1 / 2 : ℝ) ≤ ∑ i ∈ S, ∑ j ∈ S, (if i = j then 1 else 0 : ℝ) := by
  obtain ⟨S, card, -, quad⟩ := fixed_mass_kernel_purification
    (fun i j : Fin 2 => (if i = j then 1 else 0 : ℝ)) (fun i j => by simp [eq_comm])
    (fun x => by simp [Fin.sum_univ_two]; nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)])
    (fun _ => 1 / 2) (fun _ => ⟨by norm_num, by norm_num⟩) 1 (by simp)
  exact ⟨S, card, le_trans (by simp) quad⟩

-- Zero mass: the only zero-element set is empty.
example (K : Fin 3 → Fin 3 → ℝ) (sym : ∀ i j, K i j = K j i)
    (psd : ∀ x : Fin 3 → ℝ, 0 ≤ ∑ i, ∑ j, x i * K i j * x j) :
    ∃ S : Finset (Fin 3), S = ∅ ∧ (0 : ℝ) ≤ ∑ i ∈ S, ∑ j ∈ S, K i j := by
  obtain ⟨S, card, -, quad⟩ := fixed_mass_kernel_purification K sym psd (fun _ => 0)
    (fun _ => ⟨le_rfl, zero_le_one⟩) 0 (by simp)
  exact ⟨S, card_eq_zero.mp card, by simpa using quad⟩
