/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.Bandit.ObliviousAdversarial

/-!
# Regret of the uniform policy with two arms

In an oblivious adversarial bandit with two arms, the uniform policy chooses each arm with
probability `1/2` in every round, whatever the history. On every reward table `x` its regret is

  `R_n(π, x) = ½ |∑_t (x_{t,1} - x_{t,2})|`,

so on the table whose first arm always pays `1` and whose second arm always pays `0`, its regret
is `n/2`, linear in the horizon `n`, in the model of Lattimore and Szepesvári, Section 11.1.

## Main statements

* `regret_uniform_two_arms`: the formula for every horizon and every real reward table, and the
  example values `n/2` and, for `n = 2`, `1`.

## Conventions

As in `Cslib.MachineLearning.Bandit.Adversarial`, arms and rounds are counted from `0`, so the
source's `x_{t,1}` and `x_{t,2}` are `x (t - 1) 0` and `x (t - 1) 1`. The source's model takes the
rewards in `[0, 1]`, and the wiki page also takes the horizon `n ≥ 1`; the formula holds for every
horizon, `n = 0` included, where both sides are `0`, and for every real reward table.

## Proof outline

Under the action law of the uniform policy, each arm `A_t` is uniform on the two arms whatever the
earlier arms, so, by induction on the horizon with `expect_actionLaw_succ`, the expected total
reward is `𝔼[∑_t x_{t,A_t}] = ½ (S_1 + S_2)`, where `S_i = ∑_t x_{t,i}`. The best fixed arm
collects `max(S_1, S_2)`, and `max(S_1, S_2) - ½ (S_1 + S_2) = ½ |S_1 - S_2|`.

## References

* T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020,
  Section 11.1 (oblivious adversarial bandits and the regret (11.1)).
-/

@[expose] public section

open Finset

namespace Cslib.MachineLearning.Bandit.Adversarial

/- The expectation of a function plus a constant is the expectation of the function plus the
constant. -/
private theorem expect_add_const {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (p : PMF α) (f : α → ℝ) (c : ℝ) :
    p.expect (fun a ↦ f a + c) = p.expect f + c := by
  have := Fintype.ofFinite α
  rw [show (fun a ↦ f a + c) = f + fun _ ↦ c from rfl, PMF.expect_add, PMF.expect_const]

/- The expectation of a constant plus a function is the constant plus the expectation of the
function. -/
private theorem expect_const_add {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (p : PMF α) (c : ℝ) (f : α → ℝ) :
    p.expect (fun a ↦ c + f a) = c + p.expect f := by
  simp_rw [add_comm c]
  exact expect_add_const p f c

/- Under the action law of a policy that chooses each of two arms with probability `1/2` in every
round, the expected total reward on a table `x` is the average `½ (S_1 + S_2)` of the total
rewards `S_i = ∑_t x_{t,i}` of the two arms. -/
private theorem expect_total_of_uniform (π : Policy 2) (hπ : ∀ t h i, π t h i = 2⁻¹) :
    ∀ {n : ℕ} (x : Fin n → Fin 2 → ℝ),
      (actionLaw π x).expect (fun a ↦ ∑ t, x t (a t)) = (∑ t, x t 0 + ∑ t, x t 1) / 2
  | 0, x => by
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    rw [PMF.expect_const]
    norm_num
  | n + 1, x => by
    rw [expect_actionLaw_succ]
    have hinner : ∀ a : Fin n → Fin 2,
        (π n (history (Fin.init x) a)).expect
            (fun i ↦ ∑ t, x t ((Fin.snoc a i : Fin (n + 1) → Fin 2) t)) =
          ∑ t, Fin.init x t (a t) + (x (Fin.last n) 0 + x (Fin.last n) 1) / 2 := by
      intro a
      simp only [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
      rw [expect_const_add, PMF.expect_eq_sum, Fin.sum_univ_two, hπ, hπ]
      simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, Fin.init]
      ring
    simp only [hinner]
    rw [expect_add_const, expect_total_of_uniform π hπ (Fin.init x), Fin.sum_univ_castSucc,
      Fin.sum_univ_castSucc]
    simp only [Fin.init]
    ring

/- The largest of two numbers minus their average is half their distance. -/
private theorem max_sub_average (a b : ℝ) : max a b - (a + b) / 2 = 1 / 2 * |a - b| := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.2 h)]
    ring
  · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.2 h)]
    ring

/- The largest value of a function on the two arms. -/
private theorem sup'_univ_fin_two (g : Fin 2 → ℝ) : univ.sup' univ_nonempty g = max (g 0) (g 1) :=
  le_antisymm (Finset.sup'_le _ _ fun i _ ↦ by fin_cases i <;> simp)
    (max_le (le_sup' g (mem_univ 0)) (le_sup' g (mem_univ 1)))

/-- **Regret of the uniform policy with two arms.** Let `k = 2` and let `π` be a policy that
chooses each arm with probability `1/2` in every round, independently of the history. For every
horizon `n` and every real reward table `x = (x_{t,i})`,
`R_n(π, x) = ½ |∑_{t ≤ n} (x_{t,1} - x_{t,2})|`.
For example, the table with `x_{t,1} = 1` and `x_{t,2} = 0` for every `t` gives `R_n(π, x) = n/2`,
so the uniform policy has regret linear in `n` on this table; for `n = 2` the regret is `1`. The
page takes `n ≥ 1` and rewards `x ∈ [0, 1]^{n × 2}`; the formula holds for every horizon, `n = 0`
included, and every real table. Rounds and arms are counted from `0`: the source's `x_{t,1}` and
`x_{t,2}` are `x (t - 1) 0` and `x (t - 1) 1`, and the example table is `fun _ ↦ ![1, 0]`. -/
theorem regret_uniform_two_arms (π : Policy 2) (hπ : ∀ t h i, π t h i = 2⁻¹) :
    (∀ (n : ℕ) (x : Fin n → Fin 2 → ℝ), regret π x = 1 / 2 * |∑ t, (x t 0 - x t 1)|) ∧
    (∀ n : ℕ, regret π (fun _ : Fin n ↦ ![(1 : ℝ), 0]) = n / 2) ∧
    regret π (fun _ : Fin 2 ↦ ![(1 : ℝ), 0]) = 1 := by
  have hformula : ∀ (n : ℕ) (x : Fin n → Fin 2 → ℝ),
      regret π x = 1 / 2 * |∑ t, (x t 0 - x t 1)| := by
    intro n x
    rw [regret, sup'_univ_fin_two, expect_total_of_uniform π hπ x, max_sub_average,
      Finset.sum_sub_distrib]
  have hexample : ∀ n : ℕ, regret π (fun _ : Fin n ↦ ![(1 : ℝ), 0]) = n / 2 := by
    intro n
    rw [hformula]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.abs_cast]
    ring
  refine ⟨hformula, hexample, ?_⟩
  rw [hexample]
  norm_num

end Cslib.MachineLearning.Bandit.Adversarial
