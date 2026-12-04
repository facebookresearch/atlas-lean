/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Bandit.Exp3

/-!
# Bandit feedback: importance weighting and what the learner cannot see

Companion results for Exp3 (`regret_exp3_le`; Auer, Cesa-Bianchi, Freund and Schapire, *The
nonstochastic multiarmed bandit problem*, SIAM J. Comput. 32 (2002), Theorem 3.1 and
Corollary 3.2). Under bandit feedback the learner sees only the reward of the arm it played;
Exp3 replaces the unseen reward vector by the importance-weighted estimate
`ĝ(a) = x 1[a = I] / p(I)`.

For `γ ∈ (0, 1]`, Exp3's exponential weights already make every probability positive; its
uniform mixing adds the floor `γ / k` (`exp3Prob_ge`), which, for rewards in `[0, 1]`, bounds
every estimate by `k / γ` as Auer et al.'s analysis needs. The weighted sums below are algebraic
identities for any vector `p`; they are means when `p` is a probability vector.

## Main results

* `exp3Est_succ`: Exp3's estimated cumulative rewards add one `importanceEstimate` per round (a
  raw identity for every real `γ`; for `γ ∈ (0, 1]` the probabilities are the policy's).
* `sum_mul_importanceEstimate`: one round of importance weighting is unbiased for an arm of positive
  sampling probability; `sum_mul_importanceEstimate_of_eq_zero`: an arm that is never sampled has
  mean estimate `0`, so the estimate is biased exactly when that arm's reward is nonzero.
* `exp3Prob_zero`: before any observation the Exp3 probabilities are `1 / k` (a real identity for
  every `γ`); `exp3_zero_apply_toReal`: the same for the policy, `γ ∈ (0, 1]`.
* `exp3Est_one`: after one round with `k` arms, the played arm's estimate is `k` times its
  observed reward and every other arm's is `0`; with `k = 4` the reward `3 / 4` becomes `3`.
  The estimate is not the reward, path by path.
* `SameFeedback.history_xTab_eq_yTab`, `SameFeedback.not_exists_regret_of_feedback`: two
  one-round reward tables with the same reward on arm `0` but different best arms give the same
  feedback along the path that plays arm `0`, yet different realized regrets, so no function of
  the bandit feedback computes the realized regret. Full-information feedback distinguishes them
  (`SameFeedback.xTab_ne_yTab`); a policy that plays arm `1` would, too.
* `sqrt_mul_log_div_two_le_two_mul_sqrt`: the tuned full-information bound `√(T log k / 2)` is
  below the tuned Exp3 bound `2 √((e - 1) T k log k)`.
* `SameFeedback.actionLaw_apply_eq_of_firstReward_eq`: for any number of arms, two two-round
  tables that agree on arm `j` in the first round give every arm sequence starting with arm `j`
  the same probability under every policy, even though the second round's play depends on what
  was observed.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.MachineLearning.Bandit.Adversarial

open Finset

variable {k : ℕ}

/-! ### Importance weighting -/

/-- The **importance-weighted estimate** of arm `j` when arm `a` was drawn with probability `p a`
and its reward `x a` observed: `x a / p a` if `a = j`, and `0` otherwise. At a draw of probability
`0` the value is the zero extension `x a / 0 = 0`; it never enters a mean, where it is multiplied
by `p a = 0`. -/
noncomputable def importanceEstimate (j : Fin k) (x p : Fin k → ℝ) (a : Fin k) : ℝ :=
  if j = a then x a / p a else 0

/-- **Importance weighting is unbiased** for an arm `j` of positive probability: if arm `a` is
drawn with probability `p a` and only its reward `x a` is seen, the estimate of arm `j`,
`x j / p j` when `j` is drawn and `0` otherwise, has mean `x j`. -/
theorem sum_mul_importanceEstimate {p x : Fin k → ℝ} (j : Fin k) (hp : 0 < p j) :
    ∑ a, p a * importanceEstimate j x p a = x j := by
  simp only [importanceEstimate]
  rw [Finset.sum_eq_single j (fun b _ hb => by rw [ite_eq_right (fun h => hb h.symm), mul_zero])
    (fun h => absurd (Finset.mem_univ j) h), ite_eq_left rfl, mul_div_cancel₀ _ hp.ne']

/-- **An arm that is never drawn has mean estimate `0`**: its own term has weight `p j = 0`, and
every other draw gives it the estimate `0`, so the mean is `0` whatever its reward; the estimate is
biased exactly when `x j ≠ 0`. -/
theorem sum_mul_importanceEstimate_of_eq_zero {p x : Fin k → ℝ} (j : Fin k) (hp : p j = 0) :
    ∑ a, p a * importanceEstimate j x p a = 0 := by
  simp only [importanceEstimate]
  rw [Finset.sum_eq_single j (fun b _ hb => by rw [ite_eq_right (fun h => hb h.symm), mul_zero])
    (fun h => absurd (Finset.mem_univ j) h), ite_eq_left rfl, hp, zero_mul]

/-- **Exp3's estimate is importance weighting**: for every real `γ`, each round adds to the
estimated cumulative reward of arm `j` the importance-weighted estimate of `j`
(`importanceEstimate`) for the arm drawn in that round, its observed reward, and the vector
`exp3Prob γ` at the start of the round. For `γ ∈ (0, 1]` that vector is Exp3's sampling
distribution (`exp3_apply_toReal`). -/
theorem exp3Est_succ (γ : ℝ) {t : ℕ} (h : Fin (t + 1) → Fin k × ℝ) (j : Fin k) :
    exp3Est γ (t + 1) h j = exp3Est γ t (Fin.init h) j +
      importanceEstimate j (fun _ => (h (Fin.last t)).2) (exp3Prob γ (exp3Est γ t (Fin.init h)))
        (h (Fin.last t)).1 := by
  simp only [exp3Est, importanceEstimate]
  split_ifs with hj <;> simp [hj]

/-- Before any observation the Exp3 probabilities are `1 / k`, for every real `γ`. -/
theorem exp3Prob_zero [NeZero k] (γ : ℝ) (a : Fin k) : exp3Prob γ 0 a = 1 / k := by
  have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne k)
  simp only [exp3Prob, Pi.zero_apply, mul_zero, Real.exp_zero, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  field_simp
  ring

/-- The first-round probability of Exp3 as a policy: `1 / k` for every arm. -/
theorem exp3_zero_apply_toReal [NeZero k] (γ : Set.Ioc (0 : ℝ) 1) (h : Fin 0 → Fin k × ℝ)
    (a : Fin k) : (exp3 γ 0 h a).toReal = 1 / k := by
  rw [exp3_apply_toReal]
  exact exp3Prob_zero γ a

/-- **The estimates after one round**, an identity about the raw estimator for every real `γ`:
after the one-round history `(a, r)`, the estimate of `a` is `r / (1 / k) = k r` and every other
arm's estimate is `0`. For `γ ∈ (0, 1]` this is what Exp3 computes after playing `a` and
observing `r`. -/
theorem exp3Est_one [NeZero k] (γ r : ℝ) (a b : Fin k) :
    exp3Est γ 1 (fun _ => (a, r)) b = if b = a then k * r else 0 := by
  have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne k)
  simp only [exp3Est]
  split_ifs with h
  · subst h
    rw [exp3Prob_zero]
    field_simp
    simp
  · simp

/-! ### Same feedback, different comparator -/

/-- The realized regret of an arm sequence: best fixed arm's total minus the reward collected. -/
noncomputable def pathRegret [NeZero k] {T : ℕ} (x : Fin T → Fin k → ℝ) (a : Fin T → Fin k) : ℝ :=
  univ.sup' univ_nonempty (fun i ↦ ∑ t, x t i) - ∑ t, x t (a t)

namespace SameFeedback

/-- A one-round, two-armed table: arm `0` pays `1 / 2`, arm `1` pays `0`. -/
noncomputable def xTab : Fin 1 → Fin 2 → ℝ := fun _ => ![1 / 2, 0]

/-- A one-round, two-armed table: arm `0` pays `1 / 2`, arm `1` pays `1`. -/
noncomputable def yTab : Fin 1 → Fin 2 → ℝ := fun _ => ![1 / 2, 1]

/-- Playing arm `0`. -/
def playZero : Fin 1 → Fin 2 := fun _ => 0

/-- Full-information (expert) feedback distinguishes the two tables. -/
theorem xTab_ne_yTab : xTab ≠ yTab := by
  intro h
  have := congrFun (congrFun h 0) 1
  simp [xTab, yTab] at this

/-- Bandit feedback does not: after playing arm `0` both tables give the history `(0, 1 / 2)`. -/
theorem history_xTab_eq_yTab : history xTab playZero = history yTab playZero := by
  funext s
  simp [history, xTab, yTab, playZero]

/-- In the first round no policy has seen anything, so every policy has the same action law on
both tables (as on any two one-round tables). -/
theorem actionLaw_xTab_eq_yTab (π : Policy 2) : actionLaw π xTab = actionLaw π yTab := by
  have h : history (Fin.init xTab) = history (Fin.init yTab) := by
    funext a s
    exact s.elim0
  simp only [actionLaw, h]

/-- On `xTab`, playing arm `0` has realized regret `0`: arm `0` is the best arm. -/
theorem pathRegret_xTab : pathRegret xTab playZero = 0 := by
  have : univ.sup' univ_nonempty (fun i ↦ ∑ t, xTab t i) = 1 / 2 :=
    le_antisymm (sup'_le _ _ fun i _ => by fin_cases i <;> norm_num [xTab])
      (le_sup'_of_le _ (mem_univ 0) (by norm_num [xTab]))
  simp only [pathRegret, this]
  simp [xTab, playZero]

/-- On `yTab`, playing arm `0` has realized regret `1 / 2`: arm `1` pays `1`. -/
theorem pathRegret_yTab : pathRegret yTab playZero = 1 / 2 := by
  have : univ.sup' univ_nonempty (fun i ↦ ∑ t, yTab t i) = 1 :=
    le_antisymm (sup'_le _ _ fun i _ => by fin_cases i <;> norm_num [yTab])
      (le_sup'_of_le _ (mem_univ 1) (by norm_num [yTab]))
  simp only [pathRegret, this]
  simp [yTab, playZero]
  norm_num

/-- **The realized regret is not a function of the bandit feedback**: on the two one-round,
two-armed tables `xTab` and `yTab`, no rule that reads the history of playing arm `0` can report
the realized regret on both. -/
theorem not_exists_regret_of_feedback :
    ¬∃ f : (Fin 1 → Fin 2 × ℝ) → ℝ, f (history xTab playZero) = pathRegret xTab playZero ∧
      f (history yTab playZero) = pathRegret yTab playZero := by
  rintro ⟨f, hx, hy⟩
  rw [history_xTab_eq_yTab, pathRegret_xTab] at hx
  rw [pathRegret_yTab, hx] at hy
  norm_num at hy

/-- **Same first observation, same path probabilities, over two rounds.** For any number `k` of
arms and two two-round reward tables `x` and `y` that give arm `j` the same first-round reward,
every policy gives every arm sequence that starts with arm `j` the same probability on both
tables: the second round's draw depends on the observed history, and that history is the same.
(The second-round rewards on the path may differ.) -/
theorem actionLaw_apply_eq_of_firstReward_eq (π : Policy k) (x y : Fin 2 → Fin k → ℝ) (j : Fin k)
    (h : x 0 j = y 0 j) (a : Fin 2 → Fin k) (ha : a 0 = j) : actionLaw π x a = actionLaw π y a := by
  rw [actionLaw_apply, actionLaw_apply, Fin.prod_univ_two, Fin.prod_univ_two]
  have h0 : Fin.take 0 (Nat.zero_le 2) (history x a) = Fin.take 0 (Nat.zero_le 2) (history y a) :=
    funext fun s => s.elim0
  have h1 : Fin.take 1 (by norm_num) (history x a) = Fin.take 1 (by norm_num) (history y a) := by
    funext s
    fin_cases s
    simp [Fin.take, history, ha, h]
  congr 2
  · exact congrArg _ h0
  · exact congrArg _ h1

end SameFeedback

/-! ### Comparing the tuned bounds -/

/-- **The price of bandit feedback, on the bounds**: for `k ≥ 1` arms and every horizon, the tuned
full-information Hedge bound `√(T log k / 2)` is at most the tuned Exp3 bound
`2 √((e - 1) T k log k)`. -/
theorem sqrt_mul_log_div_two_le_two_mul_sqrt (T : ℕ) (hk : 1 ≤ k) :
    √(T * Real.log k / 2) ≤ 2 * √((Real.exp 1 - 1) * T * k * Real.log k) := by
  have he : 1 ≤ Real.exp 1 - 1 := by
    have := Real.add_one_lt_exp (one_ne_zero (α := ℝ)); linarith
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hl : 0 ≤ Real.log k := Real.log_nonneg hk'
  have hT : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  have h2 : √(4 * ((Real.exp 1 - 1) * T * k * Real.log k)) =
      2 * √((Real.exp 1 - 1) * T * k * Real.log k) := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  rw [← h2]
  apply Real.sqrt_le_sqrt
  have h1 : T * Real.log k ≤ (Real.exp 1 - 1) * T * k * Real.log k := by
    have : 0 ≤ T * Real.log k := mul_nonneg hT hl
    nlinarith [mul_le_mul he hk' zero_le_one (by linarith : (0 : ℝ) ≤ Real.exp 1 - 1)]
  nlinarith [mul_nonneg hT hl]

end Cslib.MachineLearning.Bandit.Adversarial
