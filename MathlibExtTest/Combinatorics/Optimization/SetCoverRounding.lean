/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Optimization.SetCoverRounding
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-!
# Tests for deterministic rounding of the set-cover linear program

Concrete instances of the results of `MathlibExt.Combinatorics.Optimization.SetCoverRounding` on
the cyclic family $S_j = \{j, j + 1\}$ of subsets of `Fin 3`, in which every element lies in
exactly two sets. With unit weights the linear relaxation has optimal value $3/2$, attained by
$x \equiv 1/2$, while every set cover has at least two sets.
-/

@[expose] public section

open MathlibExt.Combinatorics.Optimization.SetCoverRounding Finset

namespace MathlibExtTest.Combinatorics.Optimization.SetCoverRounding

/-- The cyclic family $S_j = \{j, j + 1\}$ of subsets of `Fin 3`. -/
def S : Fin 3 → Finset (Fin 3) := fun j => {j, j + 1}

theorem filter_S_zero : (univ.filter fun j => (0 : Fin 3) ∈ S j) = {0, 2} := by decide

theorem filter_S_one : (univ.filter fun j => (1 : Fin 3) ∈ S j) = {0, 1} := by decide

theorem filter_S_two : (univ.filter fun j => (2 : Fin 3) ∈ S j) = {1, 2} := by decide

theorem card_S (e : Fin 3) : (univ.filter fun j => e ∈ S j).card ≤ 2 := by
  fin_cases e <;> decide

theorem half_cover (e : Fin 3) : 1 ≤ ∑ j with e ∈ S j, (fun _ => (1 / 2 : ℝ)) j := by
  fin_cases e <;> simp [filter_S_zero, filter_S_one, filter_S_two]

/-- Rounding $x \equiv 1/2$ with $f = 2$ finds, for the element $1$, a set containing it with
$2 x_j \ge 1$ (Lemma 1.5). -/
example : ∃ j, (1 : Fin 3) ∈ S j ∧ 1 ≤ ((2 : ℕ) : ℝ) * (fun _ => (1 / 2 : ℝ)) j :=
  exists_mem_of_fractionalCover S 2 card_S _ half_cover 1

/-- With unit weights and $x \equiv 1/2$, rounding keeps all three sets, of weight
$3 \le 2 \cdot 3/2$; the bound is attained. -/
example : ∑ j : Fin 3 with 1 ≤ ((2 : ℕ) : ℝ) * (fun _ => (1 / 2 : ℝ)) j, (fun _ => (1 : ℝ)) j = 3 ∧
    ((2 : ℕ) : ℝ) * ∑ j : Fin 3, (fun _ => (1 : ℝ)) j * (fun _ => (1 / 2 : ℝ)) j = 3 := by
  constructor
  · simp only [Nat.cast_ofNat, sum_const]
    norm_num
  · simp only [Nat.cast_ofNat, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num

/-- An optimal fractional cover for unit weights has weight exactly $3/2$: at most the weight
of $x \equiv 1/2$, and at least $3/2$ because each set is counted for two elements. -/
example : ∃ x : Fin 3 → ℝ, ((∀ j, 0 ≤ x j) ∧ ∀ e, 1 ≤ ∑ j with e ∈ S j, x j) ∧
    ∑ j, (1 : ℝ) * x j = 3 / 2 := by
  obtain ⟨x, ⟨hx0, hx⟩, hmin⟩ :=
    exists_isMinOn_fractionalCover S (fun _ => (1 : ℝ)) (fun _ => zero_le_one)
      fun e => ⟨e, by simp [S]⟩
  refine ⟨x, ⟨hx0, hx⟩, le_antisymm ?_ ?_⟩
  · have := hmin (fun _ => 1 / 2) (fun _ => by norm_num) half_cover
    simp only [Fin.sum_univ_three] at this ⊢
    linarith
  · have h0 := hx 0
    have h1 := hx 1
    have h2 := hx 2
    rw [filter_S_zero, sum_pair (by decide)] at h0
    rw [filter_S_one, sum_pair (by decide)] at h1
    rw [filter_S_two, sum_pair (by decide)] at h2
    simp only [Fin.sum_univ_three]
    linarith

/-- Rounding an optimal fractional cover for unit weights has weight at most $2$ times the weight
$2$ of the set cover $\{S_0, S_1\}$ (Theorem 1.6). -/
example (x : Fin 3 → ℝ) (hx0 : ∀ j, 0 ≤ x j)
    (hmin : ∀ y : Fin 3 → ℝ, (∀ j, 0 ≤ y j) → (∀ e, 1 ≤ ∑ j with e ∈ S j, y j) →
      ∑ j, (1 : ℝ) * x j ≤ ∑ j, (1 : ℝ) * y j) :
    ∑ j with 1 ≤ ((2 : ℕ) : ℝ) * x j, (1 : ℝ) ≤ 4 := by
  have := sum_rounding_le_of_isMinOn S 2 (fun _ => (1 : ℝ)) (fun _ => zero_le_one) x hx0 hmin
    {0, 1} (by decide)
  rw [sum_pair (by decide)] at this
  norm_num at this ⊢
  linarith

end MathlibExtTest.Combinatorics.Optimization.SetCoverRounding
