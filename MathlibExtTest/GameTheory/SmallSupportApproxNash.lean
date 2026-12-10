/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SmallSupportApproxNash
import MathlibExt.Analysis.Convex.StdSimplexWeights

/-! # Tests for small-support approximate Nash equilibria

* In matching pennies, both players mixing their two strategies equally is a Nash equilibrium, and
  from it `k = 100` samples per player give a `1/2`-approximate Nash equilibrium
  (`12 ln 2 / (1/2)² < 34`).
* In any `5 × 5` game with payoffs in `[0, 1]`, every Nash equilibrium gives a `1/2`-approximate
  equilibrium from multisets of `100` strategies (`12 ln 5 / (1/2)² < 78`).
-/

namespace MathlibExtTest.GameTheory.SmallSupportApproxNash

open Convexity
open MathlibExt.GameTheory
open MathlibExt.GameTheory.LemkeHowsonWanted (IsBimatrixNash)
open MathlibExt.GameTheory.SmallSupportApproxNash

-- `12 ln n / ε²` is at most `100` when `n ≤ 5 ≤ e²` and `ε ≥ 1/2`.
private theorem bound (n : ℕ) (hn : (n : ℝ) ≤ 5) (hn0 : 0 < n) (ε : ℝ) (hε : 1 / 2 ≤ ε) :
    12 * Real.log n / ε ^ 2 ≤ (100 : ℕ) := by
  have hlog : Real.log n ≤ 2 := by
    rw [Real.log_le_iff_le_exp (by exact_mod_cast hn0)]
    have := Real.quadratic_le_exp_of_nonneg (x := 2) (by norm_num)
    linarith
  have hε2 : (1 / 4 : ℝ) ≤ ε ^ 2 := by nlinarith
  have hlog0 : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn0)
  rw [div_le_iff₀ (by linarith)]
  push_cast
  nlinarith

-- The uniform strategy on two pure strategies.
private noncomputable def half : StdSimplex ℝ (Fin 2) :=
  StdSimplex.ofWeights (fun _ => 1 / 2) (fun _ => by norm_num) (by norm_num)

-- Both players mixing equally is a Nash equilibrium of matching pennies.
private theorem isBimatrixNash_half : IsBimatrixNash (fun i j : Fin 2 => if i = j then 1 else 0)
    (fun i j : Fin 2 => if i = j then 0 else 1) half half := by
  rw [LemkeHowsonWanted.isBimatrixNash_iff_forall_pure_deviation_le]
  constructor
  · intro i
    fin_cases i <;> simp [LemkeHowsonWanted.bilinPayoff, half, Finsupp.single_apply]
  · intro j
    fin_cases j <;> simp [LemkeHowsonWanted.bilinPayoff, half, Finsupp.single_apply] <;> norm_num

-- Matching pennies.
example : ∃ (m₁ m₂ : Multiset (Fin 2)), Multiset.card m₁ = 100 ∧ Multiset.card m₂ = 100 ∧
      ∃ (x' y' : StdSimplex ℝ (Fin 2)),
        (∀ i, x'.weights i = m₁.count i / (100 : ℕ)) ∧
        (∀ j, y'.weights j = m₂.count j / (100 : ℕ)) ∧
        IsAdditiveApproxBimatrixNash (1 / 2) (fun i j => if i = j then 1 else 0)
          (fun i j => if i = j then 0 else 1) x' y' := by
  obtain ⟨m₁, m₂, h₁, h₂, -, -, x', y', hx', hy', h⟩ :=
    exists_multiset_isAdditiveApproxBimatrixNash _ _
      (fun i j => by split_ifs <;> norm_num) (fun i j => by split_ifs <;> norm_num) half half
      isBimatrixNash_half (by norm_num) (n := 2) (by simp) (by simp) (by norm_num)
      (bound 2 (by norm_num) (by norm_num) _ le_rfl)
  exact ⟨m₁, m₂, h₁, h₂, x', y', hx', hy', h⟩

-- Any `5 × 5` game.
example (A B : Fin 5 → Fin 5 → ℝ) (hA : ∀ i j, A i j ∈ Set.Icc (0 : ℝ) 1)
    (hB : ∀ i j, B i j ∈ Set.Icc (0 : ℝ) 1) (x y : StdSimplex ℝ (Fin 5))
    (hxy : IsBimatrixNash A B x y) :
    ∃ (m₁ m₂ : Multiset (Fin 5)), Multiset.card m₁ = 100 ∧ Multiset.card m₂ = 100 ∧
      ∃ (x' y' : StdSimplex ℝ (Fin 5)),
        (∀ i, x'.weights i = m₁.count i / (100 : ℕ)) ∧
        (∀ j, y'.weights j = m₂.count j / (100 : ℕ)) ∧
        IsAdditiveApproxBimatrixNash (1 / 2) A B x' y' := by
  obtain ⟨m₁, m₂, h₁, h₂, -, -, x', y', hx', hy', h⟩ :=
    exists_multiset_isAdditiveApproxBimatrixNash A B hA hB x y hxy (by norm_num) (n := 5)
      (by simp) (by simp) (by norm_num) (bound 5 (by norm_num) (by norm_num) _ le_rfl)
  exact ⟨m₁, m₂, h₁, h₂, x', y', hx', hy', h⟩

end MathlibExtTest.GameTheory.SmallSupportApproxNash
