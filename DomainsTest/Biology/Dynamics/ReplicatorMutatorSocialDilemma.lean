/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.ReplicatorMutatorSocialDilemma

/-!
# Tests for the equilibria of replicator–mutator social dilemmas with a Gaussian payoff

The examples use the mutation probability `q = 1 / 4`, where `s₁ = -3 / 8` and `s₂ = -1 / 3`,
except the monotonicity tests, which compare `q = 1 / 4` with `q = 1 / 3` and with every
`q ∈ (0, 1 / 2)`.

* Equilibria, computed from the cubic: `{0, 1 / 2}` for the Snow-Drift game `T = 3 / 2`,
  `S = 1 / 2` (`h x = (x - 1 / 2) (x - 3 / 2)`); `{0, 1 / 4, 1 / 2}` for the Stag Hunt
  `T = 2 / 3`, `S = -1 / 3`; `{0, 1 / 4, 3 / 5}` for the Stag Hunt `T = 1 / 2`, `S = -1 / 3`;
  `{0, 1 / 2}` (a double root of `h`) for `T = 1 / 2`, `S = -1 / 2`, where `T = T₁`; and `{0}` for
  the Prisoner's Dilemmas `T = 5 / 4` and `T = 3 / 2 = T₃` with `S = -1 / 2`.
* Thresholds: `T₁ = 1 / 2`, `T₂ = 25 / 18`, `T₃ = 3 / 2` at `S = -1 / 2 ≤ s₁`;
  `T₁ = 25 / 32 < T₂ = 289 / 288 < T₃ = 33 / 32` at `S = -11 / 32 ∈ (s₁, s₂)`; `S₁ = -17`,
  `S₂ = -1`, `S₃ = -2 / 3` at `T₀ = 2`; `S₁ = -17 / 2`, `S₂ = -1 / 2`, `S₃ = -1 / 6` at
  `T₀ = 1 / 2`. The counts from the four regimes match the direct computations, and at
  `S = -11 / 32` there are three equilibria at `T = 41 / 40 ∈ (T₂, T₃)` and one at
  `T = 9 / 10 ∈ (T₁, T₂)`. The orderings `T₁_lt_T₂`, `T₂_lt_T₃` and `S₂_le_S₃` apply at these
  values, and the two-equilibria criteria give two equilibria at `T = 2`, `S = -1 / 2` and not
  two at `T₀ = 2`, `S = -5 / 6`.
* Probabilities with `σ = 1`: `p₂ = 1 / 2 + 1 / 2 erf (3 / √2)`, `p₃ = 1 / 2 - 1 / 2 erf (3 / √2)`
  and `p₁ = 0` for the Snow-Drift game `T₀ = 3 / 2`, `S = 1 / 2`; `p₃ = 1 / 2`,
  `p₂ = 1 / 2 - 1 / 2 erf (1 / √2)` and `p₁ = 1 / 2 erf (1 / √2)` for the Stag Hunt `T₀ = 1 / 2`,
  `S = -1 / 2` (where `T₀ = T₁`); `p₃` at `T₀ = T₁ = 25 / 32`, `S = -11 / 32`; and for a Gaussian
  sucker's payoff, `p₂ = 1 / 2` at `T₀ = 3 / 2`, `S₀ = S₃ = -1 / 2`, `p₃ = 1 / 2` at `T₀ = 2`,
  `S₀ = S₁ = -17`, and `p₃` at `T₀ = 1 / 2`, `S₀ = S₂ = -1 / 2`.
* Monotonicity in `q`: `p₂` is larger at `q = 1 / 4` than at `q = 1 / 3` for the Snow-Drift game
  above, and tends to `1` as `q → 0⁺`, and it is smaller for the Gaussian sucker's payoff at
  `T₀ = 3 / 2`, `S₀ = -1 / 2`; for the Harmony game with `T₀ = 0` and `S₀ = 1 / 2` the
  Gaussian-sucker `p₂` is the same for every `q ∈ (0, 1 / 2)`, so it is not strictly increasing
  there.
* Each game's ordering has a witness, and `numEquilibria_gaussian_laws` gives `p₁ = 0` for the
  Snow-Drift game above.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set Real
open Domains.Biology.Dynamics.ReplicatorMutatorSocialDilemma

namespace DomainsTest.Biology.Dynamics.ReplicatorMutatorSocialDilemma

/-! ### Thresholds at `q = 1 / 4` -/

theorem s₁_quarter : s₁ (1 / 4) = -3 / 8 := by norm_num [s₁]

theorem s₂_quarter : s₂ (1 / 4) = -1 / 3 := by norm_num [s₂]

private theorem sqrt_sq_of_eq {a r : ℝ} (hr : 0 ≤ r) (h : a = r ^ 2) : √a = r := by
  rw [h, Real.sqrt_sq hr]

theorem T₁_quarter_neg_half : T₁ (-1 / 2) (1 / 4) = 1 / 2 := by
  rw [T₁, sqrt_sq_of_eq (r := 1 / 8) (by norm_num) (by norm_num)]
  norm_num

theorem T₂_quarter_neg_half : T₂ (-1 / 2) (1 / 4) = 25 / 18 := by
  rw [T₂, sqrt_sq_of_eq (r := 1 / 8) (by norm_num) (by norm_num)]
  norm_num

theorem T₃_quarter_neg_half : T₃ (-1 / 2) (1 / 4) = 3 / 2 := by norm_num [T₃]

theorem T₁_quarter : T₁ (-11 / 32) (1 / 4) = 25 / 32 := by
  rw [T₁, sqrt_sq_of_eq (r := 1 / 32) (by norm_num) (by norm_num)]
  norm_num

theorem T₂_quarter : T₂ (-11 / 32) (1 / 4) = 289 / 288 := by
  rw [T₂, sqrt_sq_of_eq (r := 1 / 32) (by norm_num) (by norm_num)]
  norm_num

theorem T₃_quarter : T₃ (-11 / 32) (1 / 4) = 33 / 32 := by norm_num [T₃]

theorem S₁_quarter_two : S₁ 2 (1 / 4) = -17 := by
  rw [S₁, sqrt_sq_of_eq (r := 1) (by norm_num) (by norm_num)]
  norm_num

theorem S₂_quarter_two : S₂ 2 (1 / 4) = -1 := by
  rw [S₂, sqrt_sq_of_eq (r := 1) (by norm_num) (by norm_num)]
  norm_num

theorem S₃_quarter_two : S₃ 2 (1 / 4) = -2 / 3 := by norm_num [S₃]

theorem S₁_quarter_half : S₁ (1 / 2) (1 / 4) = -17 / 2 := by
  rw [S₁, sqrt_sq_of_eq (r := 1 / 2) (by norm_num) (by norm_num)]
  norm_num

theorem S₂_quarter_half : S₂ (1 / 2) (1 / 4) = -1 / 2 := by
  rw [S₂, sqrt_sq_of_eq (r := 1 / 2) (by norm_num) (by norm_num)]
  norm_num

theorem S₃_quarter_half : S₃ (1 / 2) (1 / 4) = -1 / 6 := by norm_num [S₃]

/-! ### Equilibria from the cubic -/

/-- Snow-Drift game `T = 3 / 2`, `S = 1 / 2`: the cubic is `x (x - 1 / 2) (x - 3 / 2)`. -/
theorem equilibria_snowDrift : equilibria (3 / 2) (1 / 2) (1 / 4) = {0, 1 / 2} := by
  ext x
  rw [mem_equilibria_iff]
  simp only [mem_insert_iff, mem_singleton_iff, mem_Icc]
  constructor
  · rintro ⟨⟨_, h1⟩, h⟩
    have h' : x * ((x - 1 / 2) * (x - 3 / 2)) = 0 := by linear_combination h
    rcases mul_eq_zero.mp h' with h0 | h0
    · exact Or.inl h0
    · rcases mul_eq_zero.mp h0 with h2 | h2
      · exact Or.inr (by linarith)
      · linarith
  · rintro (rfl | rfl) <;> norm_num

example : numEquilibria (3 / 2) (1 / 2) (1 / 4) = 2 := by
  rw [numEquilibria, equilibria_snowDrift, ncard_pair (by norm_num)]

/-- Stag Hunt `T = 2 / 3`, `S = -1 / 3`: the cubic is `-(2 / 3) x (x - 1 / 4) (x - 1 / 2)`. -/
theorem equilibria_stagHunt : equilibria (2 / 3) (-1 / 3) (1 / 4) = {0, 1 / 4, 1 / 2} := by
  ext x
  rw [mem_equilibria_iff]
  simp only [mem_insert_iff, mem_singleton_iff, mem_Icc]
  constructor
  · rintro ⟨_, h⟩
    have h' : x * ((x - 1 / 4) * (x - 1 / 2)) = 0 := by linear_combination (-3 / 2 : ℝ) * h
    rcases mul_eq_zero.mp h' with h0 | h0
    · exact Or.inl h0
    · rcases mul_eq_zero.mp h0 with h2 | h2
      · exact Or.inr (Or.inl (by linarith))
      · exact Or.inr (Or.inr (by linarith))
  · rintro (rfl | rfl | rfl) <;> norm_num

example : numEquilibria (2 / 3) (-1 / 3) (1 / 4) = 3 := by
  rw [numEquilibria, equilibria_stagHunt,
    ncard_insert_of_notMem (by norm_num), ncard_pair (by norm_num)]

/-- Stag Hunt `T = 1 / 2`, `S = -1 / 3`: the cubic is `-(5 / 6) x (x - 1 / 4) (x - 3 / 5)`. -/
theorem equilibria_stagHunt' : equilibria (1 / 2) (-1 / 3) (1 / 4) = {0, 1 / 4, 3 / 5} := by
  ext x
  rw [mem_equilibria_iff]
  simp only [mem_insert_iff, mem_singleton_iff, mem_Icc]
  constructor
  · rintro ⟨_, h⟩
    have h' : x * ((x - 1 / 4) * (x - 3 / 5)) = 0 := by linear_combination (-6 / 5 : ℝ) * h
    rcases mul_eq_zero.mp h' with h0 | h0
    · exact Or.inl h0
    · rcases mul_eq_zero.mp h0 with h2 | h2
      · exact Or.inr (Or.inl (by linarith))
      · exact Or.inr (Or.inr (by linarith))
  · rintro (rfl | rfl | rfl) <;> norm_num

example : numEquilibria (1 / 2) (-1 / 3) (1 / 4) = 3 := by
  rw [numEquilibria, equilibria_stagHunt',
    ncard_insert_of_notMem (by norm_num), ncard_pair (by norm_num)]

/-- `T = 1 / 2 = T₁`, `S = -1 / 2`: the cubic is `-x (x - 1 / 2)²`, so `1 / 2` is a double root
of `h` and there are two equilibria. -/
theorem equilibria_double_root : equilibria (1 / 2) (-1 / 2) (1 / 4) = {0, 1 / 2} := by
  ext x
  rw [mem_equilibria_iff]
  simp only [mem_insert_iff, mem_singleton_iff, mem_Icc]
  constructor
  · rintro ⟨_, h⟩
    have h' : x * ((x - 1 / 2) * (x - 1 / 2)) = 0 := by linear_combination (-1 : ℝ) * h
    rcases mul_eq_zero.mp h' with h0 | h0
    · exact Or.inl h0
    · rcases mul_eq_zero.mp h0 with h2 | h2 <;> exact Or.inr (by linarith)
  · rintro (rfl | rfl) <;> norm_num

example : numEquilibria (1 / 2) (-1 / 2) (1 / 4) = 2 := by
  rw [numEquilibria, equilibria_double_root, ncard_pair (by norm_num)]

/-- Prisoner's Dilemma `T = 5 / 4`, `S = -1 / 2`: the cubic is `-(1 / 16) x (4 x² - x + 1)` and
`4 x² - x + 1 > 0`. -/
theorem equilibria_prisonersDilemma : equilibria (5 / 4) (-1 / 2) (1 / 4) = {0} := by
  ext x
  rw [mem_equilibria_iff]
  simp only [mem_singleton_iff, mem_Icc]
  constructor
  · rintro ⟨_, h⟩
    have h' : x * (4 * x ^ 2 - x + 1) = 0 := by linear_combination (-16 : ℝ) * h
    rcases mul_eq_zero.mp h' with h0 | h0
    · exact h0
    · nlinarith [sq_nonneg (x - 1 / 8)]
  · rintro rfl
    norm_num

example : numEquilibria (5 / 4) (-1 / 2) (1 / 4) = 1 := by
  rw [numEquilibria, equilibria_prisonersDilemma, ncard_singleton]

/-- Prisoner's Dilemma `T = 3 / 2 = T₃`, `S = -1 / 2 ≤ s₁`: the cubic is `-x² / 4`. -/
theorem equilibria_at_T₃ : equilibria (3 / 2) (-1 / 2) (1 / 4) = {0} := by
  ext x
  rw [mem_equilibria_iff]
  simp only [mem_singleton_iff, mem_Icc]
  constructor
  · rintro ⟨_, h⟩
    have h' : x ^ 2 = 0 := by linear_combination (-4 : ℝ) * h
    exact pow_eq_zero_iff (two_ne_zero) |>.mp h'
  · rintro rfl
    norm_num

example : numEquilibria (3 / 2) (-1 / 2) (1 / 4) = 1 := by
  rw [numEquilibria, equilibria_at_T₃, ncard_singleton]

/-! ### The counts from the four regimes -/

private theorem quarter_pos : (0 : ℝ) < 1 / 4 := by norm_num

private theorem quarter_lt : (1 / 4 : ℝ) < 1 / 2 := by norm_num

-- `S = 1 / 2 > s₂`: `T = 3 / 2 ≥ T₃ = -3 / 2` gives two equilibria, as computed above.
example : numEquilibria (3 / 2) (1 / 2) (1 / 4) = 2 := by
  rw [numEquilibria_of_s₂_lt quarter_pos quarter_lt (by rw [s₂_quarter]; norm_num)]
  norm_num [T₃]

-- `S = -1 / 2 ≤ s₁`, with `T₁ = 1 / 2` and `T₃ = 3 / 2`: three equilibria for `T = 1 / 4`, two
-- at `T = T₁`, one at `T = 5 / 4` and at `T = T₃`, two for `T = 2`.
example : numEquilibria (1 / 4) (-1 / 2) (1 / 4) = 3 := by
  rw [numEquilibria_of_le_s₁ quarter_pos quarter_lt (by rw [s₁_quarter]; norm_num),
    T₁_quarter_neg_half]
  norm_num

example : numEquilibria (1 / 2) (-1 / 2) (1 / 4) = 2 := by
  rw [numEquilibria_of_le_s₁ quarter_pos quarter_lt (by rw [s₁_quarter]; norm_num),
    T₁_quarter_neg_half]
  norm_num

example : numEquilibria (5 / 4) (-1 / 2) (1 / 4) = 1 := by
  rw [numEquilibria_of_le_s₁ quarter_pos quarter_lt (by rw [s₁_quarter]; norm_num),
    T₁_quarter_neg_half, T₃_quarter_neg_half]
  norm_num

example : numEquilibria (3 / 2) (-1 / 2) (1 / 4) = 1 := by
  rw [numEquilibria_of_le_s₁ quarter_pos quarter_lt (by rw [s₁_quarter]; norm_num),
    T₁_quarter_neg_half, T₃_quarter_neg_half]
  norm_num

example : numEquilibria 2 (-1 / 2) (1 / 4) = 2 := by
  rw [numEquilibria_of_le_s₁ quarter_pos quarter_lt (by rw [s₁_quarter]; norm_num),
    T₁_quarter_neg_half, T₃_quarter_neg_half]
  norm_num

-- `S = -11 / 32 ∈ (s₁, s₂)`, with `T₁ = 25 / 32 < T₂ = 289 / 288 < T₃ = 33 / 32`.
private theorem mid_regime : s₁ (1 / 4) < -11 / 32 ∧ (-11 / 32 : ℝ) < s₂ (1 / 4) := by
  rw [s₁_quarter, s₂_quarter]
  norm_num

example : numEquilibria (1 / 2) (-11 / 32) (1 / 4) = 3 := by
  rw [numEquilibria_of_s₁_lt_of_lt_s₂ quarter_pos quarter_lt mid_regime.1 mid_regime.2,
    T₁_quarter, T₂_quarter, T₃_quarter]
  norm_num

example : numEquilibria (9 / 10) (-11 / 32) (1 / 4) = 1 := by
  rw [numEquilibria_of_s₁_lt_of_lt_s₂ quarter_pos quarter_lt mid_regime.1 mid_regime.2,
    T₁_quarter, T₂_quarter, T₃_quarter]
  norm_num

example : numEquilibria (41 / 40) (-11 / 32) (1 / 4) = 3 := by
  rw [numEquilibria_of_s₁_lt_of_lt_s₂ quarter_pos quarter_lt mid_regime.1 mid_regime.2,
    T₁_quarter, T₂_quarter, T₃_quarter]
  norm_num

example : numEquilibria (289 / 288) (-11 / 32) (1 / 4) = 2 := by
  rw [numEquilibria_of_s₁_lt_of_lt_s₂ quarter_pos quarter_lt mid_regime.1 mid_regime.2,
    T₁_quarter, T₂_quarter, T₃_quarter]
  norm_num

example : numEquilibria (33 / 32) (-11 / 32) (1 / 4) = 2 := by
  rw [numEquilibria_of_s₁_lt_of_lt_s₂ quarter_pos quarter_lt mid_regime.1 mid_regime.2,
    T₁_quarter, T₂_quarter, T₃_quarter]
  norm_num

-- `S = s₂ = -1 / 3`, where `T₁ = T₂ = 8 / 9` and `T₃ = 1`: three equilibria at `T = 1 / 2`
-- (as computed above), two at `T = T₁`.
theorem T₁_quarter_s₂ : T₁ (-1 / 3) (1 / 4) = 8 / 9 := by
  rw [T₁, sqrt_sq_of_eq (r := 0) le_rfl (by norm_num)]
  norm_num

example : numEquilibria (1 / 2) (-1 / 3) (1 / 4) = 3 := by
  rw [numEquilibria_of_eq_s₂ quarter_pos quarter_lt s₂_quarter.symm, T₁_quarter_s₂]
  norm_num [T₃]

example : numEquilibria (8 / 9) (-1 / 3) (1 / 4) = 2 := by
  rw [numEquilibria_of_eq_s₂ quarter_pos quarter_lt s₂_quarter.symm, T₁_quarter_s₂]
  norm_num

-- For a Gaussian sucker's payoff at `T₀ = 2 ≥ (1 - q)² / (1 - 2q) = 9 / 8`: three equilibria
-- exactly for `S < S₁ = -17`; at `T₀ = 1 / 2 ≤ 9 / 8`, three equilibria at `S = -1 / 3`, between
-- `S₂ = -1 / 2` and `S₃ = -1 / 6`.
example : numEquilibria 2 (-5 / 6) (1 / 4) ≠ 3 := by
  rw [Ne, numEquilibria_eq_three_iff_of_le_T₀ quarter_pos quarter_lt (by norm_num),
    S₁_quarter_two]
  norm_num

example : numEquilibria 2 (-18) (1 / 4) = 3 := by
  rw [numEquilibria_eq_three_iff_of_le_T₀ quarter_pos quarter_lt (by norm_num), S₁_quarter_two]
  norm_num

example : numEquilibria (1 / 2) (-1 / 3) (1 / 4) = 3 := by
  rw [numEquilibria_eq_three_iff_of_T₀_le quarter_pos quarter_lt (by norm_num) (by norm_num),
    S₁_quarter_half, S₂_quarter_half, S₃_quarter_half]
  norm_num

-- The public threshold orderings and the two-equilibria criteria, at the values above.
example : T₁ (-11 / 32) (1 / 4) < T₂ (-11 / 32) (1 / 4) :=
  T₁_lt_T₂ quarter_pos quarter_lt mid_regime.2

example : T₂ (-11 / 32) (1 / 4) < T₃ (-11 / 32) (1 / 4) :=
  T₂_lt_T₃ quarter_pos quarter_lt mid_regime.1 mid_regime.2.le

example : S₂ 2 (1 / 4) ≤ S₃ 2 (1 / 4) := S₂_le_S₃ quarter_pos quarter_lt (by norm_num)

-- `T = 2` avoids `T₁ = 1 / 2`, `T₂ = 25 / 18` and `T₃ = 3 / 2` at `S = -1 / 2`, and `2 > T₃`.
example : numEquilibria 2 (-1 / 2) (1 / 4) = 2 := by
  rw [numEquilibria_eq_two_iff_T₃_lt quarter_pos quarter_lt
    (by rw [T₁_quarter_neg_half]; norm_num) (by rw [T₂_quarter_neg_half]; norm_num)
    (by rw [T₃_quarter_neg_half]; norm_num), T₃_quarter_neg_half]
  norm_num

-- `S = -5 / 6` avoids `S₁ = -17`, `S₂ = -1` and `S₃ = -2 / 3` at `T₀ = 2`, and `S < S₃`.
example : numEquilibria 2 (-5 / 6) (1 / 4) ≠ 2 := by
  rw [Ne, numEquilibria_eq_two_iff_S₃_lt quarter_pos quarter_lt
    (by rw [S₁_quarter_two]; norm_num) (by rw [S₂_quarter_two]; norm_num)
    (by rw [S₃_quarter_two]; norm_num), S₃_quarter_two]
  norm_num

/-! ### Gaussian probabilities, `σ = 1` -/

private theorem one_mul_sqrt_two : (1 : ℝ) * √2 = √2 := one_mul _

-- Snow-Drift game `T₀ = 3 / 2`, `S = 1 / 2`: `T₃ = -3 / 2`.
example : probRandomTemptation (3 / 2) (1 / 2) 1 (1 / 4) 2 = 1 / 2 + 1 / 2 * erf (3 / √2) := by
  rw [probRandomTemptation_two quarter_pos quarter_lt one_pos, one_mul_sqrt_two,
    show T₃ (1 / 2) (1 / 4) - 3 / 2 = -3 by norm_num [T₃], neg_div, erf_neg]
  ring

example : probRandomTemptation (3 / 2) (1 / 2) 1 (1 / 4) 3 = 1 / 2 - 1 / 2 * erf (3 / √2) := by
  rw [probRandomTemptation_three_of_s₂_le quarter_pos quarter_lt one_pos _
      (by rw [s₂_quarter]; norm_num), one_mul_sqrt_two,
    show T₃ (1 / 2) (1 / 4) - 3 / 2 = -3 by norm_num [T₃], neg_div, erf_neg]
  ring

example : probRandomTemptation (3 / 2) (1 / 2) 1 (1 / 4) 1 = 0 :=
  (probRandomTemptation_of_pos quarter_pos quarter_lt one_pos _ (by norm_num)).2.1

-- Stag Hunt `T₀ = 1 / 2 = T₁`, `S = -1 / 2 ≤ s₁`, `T₃ = 3 / 2`.
theorem p₃_stagHunt : probRandomTemptation (1 / 2) (-1 / 2) 1 (1 / 4) 3 = 1 / 2 := by
  rw [probRandomTemptation_three_of_le_s₁ quarter_pos quarter_lt one_pos _
    (by rw [s₁_quarter]; norm_num), T₁_quarter_neg_half, sub_self, zero_div, erf_zero]
  norm_num

theorem p₂_stagHunt :
    probRandomTemptation (1 / 2) (-1 / 2) 1 (1 / 4) 2 = 1 / 2 - 1 / 2 * erf (1 / √2) := by
  rw [probRandomTemptation_two quarter_pos quarter_lt one_pos, T₃_quarter_neg_half,
    one_mul_sqrt_two]
  norm_num

example : probRandomTemptation (1 / 2) (-1 / 2) 1 (1 / 4) 1 = 1 / 2 * erf (1 / √2) := by
  rw [probRandomTemptation_one quarter_pos, p₂_stagHunt, p₃_stagHunt]
  ring

-- `T₀ = T₁ = 25 / 32`, `S = -11 / 32 ∈ (s₁, s₂)`: `T₃ - T₀ = 1 / 4` and `T₂ - T₀ = 2 / 9`.
example : probRandomTemptation (25 / 32) (-11 / 32) 1 (1 / 4) 3 =
    1 / 2 * (1 + erf (1 / 4 / √2) - erf (2 / 9 / √2)) := by
  rw [probRandomTemptation_three_of_s₁_lt_of_lt_s₂ quarter_pos quarter_lt one_pos _
    mid_regime.1 mid_regime.2, T₁_quarter, T₂_quarter, T₃_quarter, one_mul_sqrt_two]
  norm_num [erf_zero]

-- Gaussian sucker's payoff, `T₀ = 3 / 2`, `S₀ = S₃ = -1 / 2`.
example : probRandomSucker (3 / 2) (-1 / 2) 1 (1 / 4) 2 = 1 / 2 := by
  rw [probRandomSucker_two quarter_pos quarter_lt one_pos,
    show S₃ (3 / 2) (1 / 4) - -1 / 2 = 0 by norm_num [S₃], zero_div, erf_zero]
  norm_num

-- `T₀ = 2 ≥ 9 / 8`, `S₀ = S₁ = -17`.
example : probRandomSucker 2 (-17) 1 (1 / 4) 3 = 1 / 2 := by
  rw [probRandomSucker_three_of_le_T₀ quarter_pos quarter_lt one_pos _ (by norm_num),
    S₁_quarter_two, sub_self, zero_div, erf_zero]
  norm_num

-- `T₀ = 1 / 2 ≤ 9 / 8`, `S₀ = S₂ = -1 / 2`: `S₁ - S₀ = -8` and `S₃ - S₀ = 1 / 3`.
example : probRandomSucker (1 / 2) (-1 / 2) 1 (1 / 4) 3 =
    1 / 2 * (1 + erf (-8 / √2) + erf (1 / 3 / √2)) := by
  rw [probRandomSucker_three_of_T₀_le quarter_pos quarter_lt one_pos _ (by norm_num)
    (by norm_num), S₁_quarter_half, S₂_quarter_half, S₃_quarter_half, one_mul_sqrt_two]
  norm_num [erf_zero]

/-! ### Monotonicity in `q` -/

example : probRandomTemptation (3 / 2) (1 / 2) 1 (1 / 3) 2 <
    probRandomTemptation (3 / 2) (1 / 2) 1 (1 / 4) 2 :=
  strictAntiOn_probRandomTemptation_two one_pos _ (by norm_num) ⟨by norm_num, by norm_num⟩
    ⟨by norm_num, by norm_num⟩ (by norm_num)

example : probRandomSucker (3 / 2) (-1 / 2) 1 (1 / 4) 2 <
    probRandomSucker (3 / 2) (-1 / 2) 1 (1 / 3) 2 :=
  strictMonoOn_probRandomSucker_two one_pos _ (by norm_num) ⟨by norm_num, by norm_num⟩
    ⟨by norm_num, by norm_num⟩ (by norm_num)

/-- Harmony game with `T₀ = 0`: `S₃ = 0` for every `q`, so the Gaussian-sucker `p₂` does not
depend on `q`. -/
example {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) (1 / 2)) :
    probRandomSucker 0 (1 / 2) 1 q 2 = probRandomSucker 0 (1 / 2) 1 (1 / 4) 2 := by
  rw [probRandomSucker_two hq.1 hq.2 one_pos, probRandomSucker_two quarter_pos quarter_lt one_pos]
  norm_num [S₃]

example : Tendsto (fun q => probRandomTemptation (3 / 2) (1 / 2) 1 q 2) (𝓝[>] 0) (𝓝 1) :=
  tendsto_probRandomTemptation_two_of_pos one_pos _ (by norm_num)

/-! ### The four games and the stating theorem -/

example : SocialDilemma.prisonersDilemma.Ordering (3 / 2) (-1 / 2) := by
  norm_num [SocialDilemma.Ordering]

example : SocialDilemma.snowDrift.Ordering (3 / 2) (1 / 2) := by
  norm_num [SocialDilemma.Ordering]

example : SocialDilemma.stagHunt.Ordering (1 / 2) (-1 / 2) := by
  norm_num [SocialDilemma.Ordering]

example : SocialDilemma.harmony.Ordering 0 (1 / 2) := by
  norm_num [SocialDilemma.Ordering]

example : ¬ SocialDilemma.harmony.Ordering 1 (1 / 2) := by
  norm_num [SocialDilemma.Ordering]

example : probRandomTemptation (3 / 2) (1 / 2) 1 (1 / 4) 1 = 0 :=
  (((numEquilibria_gaussian_laws.2.2.2 1 one_pos).2.1 .snowDrift (3 / 2) (1 / 2) (Or.inl rfl)
    (by norm_num [SocialDilemma.Ordering])).1 (1 / 4) quarter_pos quarter_lt).2.1

end DomainsTest.Biology.Dynamics.ReplicatorMutatorSocialDilemma
