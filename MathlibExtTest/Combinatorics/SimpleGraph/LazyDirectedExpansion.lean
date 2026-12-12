/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.LazyDirectedExpansion
import Mathlib.Data.Fin.VecNotation

/-! # A clockwise three-cycle with and without holding

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012 version, §4.1, Theorem 4.14(2) and discussion, p. 89. The text warns
that periodic walks need not contract; these nonsymmetric examples and exact counts are
provided here, not examples specified by the theorem. -/

namespace LazyDirectedExpansionTests

open Finset Matrix MathlibExt.Combinatorics.LazyDirected MathlibExt.Combinatorics.SpectralExpander

private abbrev V := Fin 3
private def turn (i : V) (_ : Fin 1) := i + 1
private def lazyTurn (i : V) (l : Fin 4) := if l < 2 then i else i + 1
private noncomputable def P (n : ℕ) (g : V → Fin n → V) : Matrix V V ℝ :=
  fun i j ↦ (#{l | g i l = j} : ℝ) / n

-- Every cut of size at most half has normalized outgoing flow at least |S| (empty sets
-- included). Yet the nonlazy walk permutes the test coordinates and preserves their norm.
example : (∀ S : Finset V, 2 * S.card ≤ 3 → S.card ≤ ∑ u ∈ S, #{l | turn u l ∉ S}) ∧
    ∀ c : ℝ, 0 ≤ c → c < 1 → ¬IsSpectralBound (P 1 turn) c := by
  refine ⟨by decide +kernel, ?_⟩
  intro c hc hc' hb
  have he := hb (![1, -1, 0] : V → ℝ) (by norm_num [Fin.sum_univ_three])
  have hm : P 1 turn = !![0, 1, 0; 0, 0, 1; 1, 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [P, turn, card_filter, Fin.ext_iff]
  rw [hm] at he
  norm_num [mulVec, dotProduct, Fin.sum_univ_three] at he
  rw [abs_of_nonneg hc] at he; exact hc'.not_ge he

-- With two stay labels and two clockwise labels, α=φ=1/2. Vadhan's guarantee is 15/16,
-- for both the transition acting on functions and its transpose acting on column laws.
example : IsSpectralBound (P 4 lazyTurn) (15 / 16) ∧ IsSpectralBound (P 4 lazyTurn)ᵀ (15 / 16) := by
  have inc : ∀ v, ∑ u, #{l | lazyTurn u l = v} = Fintype.card (Fin 4) := by decide +kernel
  have loops (u : V) : #{l | lazyTurn u l = u} = 2 := by fin_cases u <;> decide +kernel
  have cut : ∀ S : Finset V, 2 * S.card ≤ 3 → 2 * S.card ≤ ∑ u ∈ S, #{l | lazyTurn u l ∉ S} := by
    decide +kernel
  have h := labeled_singular_of_cut lazyTurn inc (α := 1 / 2) (φ := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun i ↦ by rw [loops]; norm_num)
    (fun S hs ↦ by
      have hh : (2 : ℝ) * S.card ≤ ∑ u ∈ S, (#{l | lazyTurn u l ∉ S} : ℝ) := by
        exact_mod_cast cut S hs
      norm_num; linarith)
  rw [← show (1 - 1 / 2 * (1 / 2) ^ 2 / 2 : ℝ) = 15 / 16 by norm_num]
  exact h

end LazyDirectedExpansionTests
