/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.Bandit.Exp3

/-!
# Exp3 tests

Checks of Exp3 on concrete inputs and edge cases: in the first round, and at every round when
`γ = 1`, it draws each of the `k` arms with probability `1 / k`; after one round, the estimate of
the arm played is `k` times its reward and the other estimates are `0`; the estimates are unbiased;
with one arm or over zero rounds Exp3 has zero regret; and the two bounds of the main theorem on
two-armed tables.
-/

namespace CSLibExtTest.MachineLearning.Bandit.Exp3

open Finset Cslib.MachineLearning.Bandit.Adversarial

/-- When all estimated cumulative rewards are equal, as in the first round, each of the `k` arms has
probability `1 / k`. -/
theorem exp3Prob_const {k : ℕ} [NeZero k] (γ c : ℝ) (a : Fin k) :
    exp3Prob γ (fun _ ↦ c) a = 1 / k := by
  have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne k)
  simp only [exp3Prob, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

/-- In the first round, Exp3 draws each of the `k` arms with probability `1 / k`. -/
example {k : ℕ} [NeZero k] (γ : Set.Ioc (0 : ℝ) 1) (h : Fin 0 → Fin k × ℝ) (a : Fin k) :
    (exp3 γ 0 h a).toReal = 1 / k := by
  rw [exp3_apply_toReal]
  exact exp3Prob_const _ 0 a

/-- With `γ = 1`, Exp3 draws each of the `k` arms with probability `1 / k` at every history. -/
example {k : ℕ} [NeZero k] (S : Fin k → ℝ) (a : Fin k) : exp3Prob 1 S a = 1 / k := by
  simp [exp3Prob]

/-- After one round in which arm `i` paid `r`, the estimate of arm `i` is `k r` and the estimates of
the other arms are `0`. -/
example {k : ℕ} [NeZero k] (γ : ℝ) (i : Fin k) (r : ℝ) (a : Fin k) :
    exp3Est γ 1 (fun _ ↦ (i, r)) a = if a = i then k * r else 0 := by
  have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne k)
  change (0 : ℝ) + (if a = i then r / exp3Prob γ (fun _ ↦ (0 : ℝ)) a else 0) = _
  rw [exp3Prob_const, zero_add]
  split_ifs <;> field_simp

/-- The estimates are unbiased: under the action law of Exp3, the expected estimated cumulative
reward of each arm is its cumulative reward. -/
example {k T : ℕ} [NeZero k] (γ : Set.Ioc (0 : ℝ) 1) (x : Fin T → Fin k → ℝ) (j : Fin k) :
    (actionLaw (exp3 γ) x).expect (fun a ↦ exp3Est γ T (history x a) j) = ∑ t, x t j :=
  expect_exp3Est γ x j

/-- With one arm, Exp3 has zero regret. -/
example {T : ℕ} (γ : Set.Ioc (0 : ℝ) 1) (x : Fin T → Fin 1 → ℝ) : regret (exp3 γ) x = 0 :=
  regret_fin_one _ x

/-- Over zero rounds, Exp3 has zero regret. -/
example {k : ℕ} [NeZero k] (γ : Set.Ioc (0 : ℝ) 1) (x : Fin 0 → Fin k → ℝ) :
    regret (exp3 γ) x = 0 :=
  regret_fin_zero _ x

/-- The first bound on two-armed tables with rewards in `[0, 1]`: the weak regret of Exp3 is at most
`(e - 1) γ G_max + 2 ln 2 / γ`. -/
example {T : ℕ} (γ : Set.Ioc (0 : ℝ) 1) (x : Fin T → Fin 2 → ℝ)
    (hx : ∀ t i, x t i ∈ Set.Icc (0 : ℝ) 1) :
    regret (exp3 γ) x ≤
      (Real.exp 1 - 1) * γ * max (∑ t, x t 0) (∑ t, x t 1) + 2 * Real.log 2 / γ := by
  have hmax : univ.sup' univ_nonempty (fun i ↦ ∑ t, x t i) = max (∑ t, x t 0) (∑ t, x t 1) :=
    le_antisymm (sup'_le _ _ fun i _ ↦ by fin_cases i <;> simp)
      (max_le (le_sup' (fun i ↦ ∑ t, x t i) (mem_univ 0))
        (le_sup' (fun i ↦ ∑ t, x t i) (mem_univ 1)))
  have := (regret_exp3_le (k := 2) T).1 γ x hx
  rw [hmax] at this
  simpa using this

/-- The tuned bound on two-armed tables with rewards in `[0, 1]`: for every horizon `T`, some
`γ ∈ (0, 1]` gives weak regret at most `2 √((e - 1) T · 2 ln 2)` on every such table. -/
example (T : ℕ) : ∃ γ : Set.Ioc (0 : ℝ) 1, ∀ x : Fin T → Fin 2 → ℝ,
    (∀ t i, x t i ∈ Set.Icc (0 : ℝ) 1) →
      regret (exp3 γ) x ≤ 2 * Real.sqrt ((Real.exp 1 - 1) * T * 2 * Real.log 2) := by
  simpa using (regret_exp3_le (k := 2) T).2

end CSLibExtTest.MachineLearning.Bandit.Exp3
