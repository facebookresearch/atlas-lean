/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.Bandit.ObliviousAdversarial
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CSLibExt.MachineLearning.Bandit.ObliviousAdversarialLossForm
import CSLibExt.MachineLearning.Hedge
import CSLibExt.MachineLearning.Bandit.EXP3

/-!
# Regret of Exp3 for adversarial bandits

Exp3 with learning rate `η` is a policy for a `k`-armed oblivious adversarial bandit. In round `t`
it chooses arm `j` with probability `P_t(j) = exp (-η Ŝ_t(j)) / ∑_l exp (-η Ŝ_t(l))`, where
`Ŝ_t(j) = ∑_{s<t} Ŷ_s(j)` sums the importance-weighted loss estimates
`Ŷ_s(j) = 1[a_s = j] (1 - r_s) / P_s(j)` of the earlier rounds, `a_s` being the arm chosen and
`r_s` the reward observed in round `s`. On a reward table with rewards in `[0, 1]`, with `k ≥ 2`
arms and a horizon `n ≥ 1`, its regret is at most `2 √(n k log k)` for `η = √(log k / (n k))` and
at most `√(2 n k log k)` for `η = √(2 log k / (n k))` (Lattimore and Szepesvári, Theorem 11.2).

## Main definitions

* `exp3HedgeProb η S`: the distribution `j ↦ exp (-η S j) / ∑_l exp (-η S l)` for the cumulative
  estimated losses `S`.
* `exp3HedgeEst η t h`: the cumulative estimated losses `Ŝ` after a history `h` of `t` rounds.
* `exp3Hedge η`: Exp3 with learning rate `η`, a policy in the sense of `Policy`.

## Main statements

* `regret_exp3Hedge_le`: the regret bounds `2 √(n k log k)` and `√(2 n k log k)` for the two
  learning rates.

## Proof outline

* Along each arm sequence `a`, the loss estimates of Exp3 form a list of nonnegative loss vectors
  for Hedge (`exp3HedgeLosses`), the EXP3 importance-weighted loss estimates (`lossEst`). The
  distribution of Exp3 in each round is the distribution that Hedge plays on them, from unit
  weights (`weights_exp3HedgeLosses`), so the loss of Hedge is the loss `∑_t (1 - x_{t,a_t})` of
  the arms (`algLoss_exp3HedgeLosses`), and the second-order Hedge bounds apply.
* Under the action law of Exp3, the total estimated loss of an arm `i` has expectation
  `∑_t (1 - x_{t,i})` (`expect_expertLoss_exp3HedgeLosses`, by the unbiasedness
  `lossEst_expectation`), and the summed second moments have expectation
  `∑_t ∑_j (1 - x_{t,j}) ^ 2` (`expect_algSq_exp3HedgeLosses`).
* So the regret is at most `log k / η + η M` and `log k / η + η M / 2`, with
  `M = ∑_t ∑_j (1 - x_{t,j}) ^ 2 ≤ n k` (`regret_exp3Hedge_le_of_pos`), and the two learning
  rates give the two bounds.

## Conventions

Rounds and arms are counted from `0`, as in the module
`CSLibExt.MachineLearning.Bandit.ObliviousAdversarial`: the policy's distribution at a history of
`t` rounds is the source's `P_{t+1}`.

## References

* T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020,
  Section 11.3 (Exp3, Eq. (11.7) and Algorithm 9) and Theorem 11.2 with its proof.
-/

@[expose] public section

open Finset Cslib.MachineLearning.Hedge MathlibExt.Probability.EXP3

namespace Cslib.MachineLearning.Bandit.Adversarial

variable {k : ℕ}

/- The distribution of Exp3 with learning rate `η` when the cumulative estimated losses are `S`:
arm `j` has probability `exp (-η S j) / ∑_l exp (-η S l)`. -/
noncomputable def exp3HedgeProb (η : ℝ) (S : Fin k → ℝ) (j : Fin k) : ℝ :=
  Real.exp (-η * S j) / ∑ l, Real.exp (-η * S l)

/- The cumulative estimated losses of Exp3 with learning rate `η` after a history `h` of `t`
rounds: the estimate of round `s` adds `(1 - r_s) / P_s(a_s)` to the arm `a_s` chosen, where `r_s`
is the reward observed and `P_s` the distribution of round `s`. -/
noncomputable def exp3HedgeEst (η : ℝ) : (t : ℕ) → (Fin t → Fin k × ℝ) → Fin k → ℝ
  | 0, _ => 0
  | t + 1, h => fun j ↦ exp3HedgeEst η t (Fin.init h) j +
      if j = (h (Fin.last t)).1 then
        (1 - (h (Fin.last t)).2) / exp3HedgeProb η (exp3HedgeEst η t (Fin.init h)) j
      else 0

theorem exp3HedgeProb_pos [NeZero k] (η : ℝ) (S : Fin k → ℝ) (j : Fin k) :
    0 < exp3HedgeProb η S j :=
  div_pos (Real.exp_pos _) (sum_pos (fun _ _ ↦ Real.exp_pos _) univ_nonempty)

theorem sum_exp3HedgeProb [NeZero k] (η : ℝ) (S : Fin k → ℝ) : ∑ j, exp3HedgeProb η S j = 1 := by
  simp only [exp3HedgeProb, ← sum_div]
  exact div_self (sum_pos (fun _ _ ↦ Real.exp_pos _) univ_nonempty).ne'

/- Exp3 with learning rate `η`: at a history `h` of `t` rounds it draws the arm `j` with
probability `exp3HedgeProb η (exp3HedgeEst η t h) j`. -/
noncomputable def exp3Hedge [NeZero k] (η : ℝ) : Policy k := fun t h ↦
  PMF.ofFintype (fun j ↦ ENNReal.ofReal (exp3HedgeProb η (exp3HedgeEst η t h) j)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ (exp3HedgeProb_pos η _ j).le,
      sum_exp3HedgeProb, ENNReal.ofReal_one])

theorem expect_exp3Hedge [NeZero k] (η : ℝ) (t : ℕ) (h : Fin t → Fin k × ℝ) (f : Fin k → ℝ) :
    (exp3Hedge η t h).expect f = ∑ j, exp3HedgeProb η (exp3HedgeEst η t h) j * f j := by
  rw [PMF.expect_eq_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [exp3Hedge, PMF.ofFintype_apply, ENNReal.toReal_ofReal (exp3HedgeProb_pos η _ j).le]

/- Along the arms `a` on the table `x`, the loss estimates of Exp3 with learning rate `η`, as a
list of loss vectors for Hedge: in round `t`, the EXP3 estimate `lossEst P_t y_t a_t` of the losses
`y_t = (1 - x_{t,j})_j`, where `P_t` is the distribution of Exp3 at the history of the earlier
rounds. -/
private noncomputable def exp3HedgeLosses (η : ℝ) :
    {n : ℕ} → (Fin n → Fin k → ℝ) → (Fin n → Fin k) → List (Fin k → ℝ)
  | 0, _, _ => []
  | n + 1, x, a => exp3HedgeLosses η (Fin.init x) (Fin.init a) ++
      [lossEst (exp3HedgeProb η (exp3HedgeEst η n (history (Fin.init x) (Fin.init a))))
        (fun j ↦ 1 - x (Fin.last n) j) (a (Fin.last n))]

private theorem exp3HedgeLosses_snoc (η : ℝ) {n : ℕ} (x : Fin (n + 1) → Fin k → ℝ)
    (a : Fin n → Fin k) (i : Fin k) :
    exp3HedgeLosses η x (Fin.snoc a i : Fin (n + 1) → Fin k) =
      exp3HedgeLosses η (Fin.init x) a ++
        [lossEst (exp3HedgeProb η (exp3HedgeEst η n (history (Fin.init x) a)))
          (fun j ↦ 1 - x (Fin.last n) j) i] := by
  rw [exp3HedgeLosses, Fin.init_snoc, Fin.snoc_last]

private theorem expertLoss_append_singleton (i : Fin k) (ls : List (Fin k → ℝ)) (v : Fin k → ℝ) :
    expertLoss i (ls ++ [v]) = expertLoss i ls + v i := by
  simp [expertLoss]

/- The total estimated loss of an arm along the arms `a` is the cumulative estimated loss of
Exp3 at the history of `a`. -/
private theorem expertLoss_exp3HedgeLosses (η : ℝ) :
    ∀ {n : ℕ} (x : Fin n → Fin k → ℝ) (a : Fin n → Fin k) (j : Fin k),
      expertLoss j (exp3HedgeLosses η x a) = exp3HedgeEst η n (history x a) j
  | 0, x, a, j => by simp [exp3HedgeLosses, expertLoss, exp3HedgeEst]
  | n + 1, x, a, j => by
    rw [exp3HedgeLosses, expertLoss_append_singleton,
      expertLoss_exp3HedgeLosses η (Fin.init x) (Fin.init a) j]
    have hi : Fin.init (history x a) = history (Fin.init x) (Fin.init a) := rfl
    simp only [exp3HedgeEst, hi, history_apply]
    congr 1
    by_cases hj : j = a (Fin.last n)
    · rw [hj]
      simp [lossEst]
    · simp [lossEst, hj, Ne.symm hj]

/- From unit weights, the Hedge weights after the loss estimates along `a` are the exponential
weights of Exp3. -/
private theorem weights_exp3HedgeLosses (η : ℝ) {n : ℕ} (x : Fin n → Fin k → ℝ)
    (a : Fin n → Fin k) :
    weights η (exp3HedgeLosses η x a) (fun _ ↦ 1) =
      fun j ↦ Real.exp (-η * exp3HedgeEst η n (history x a) j) := by
  funext j
  rw [weights_apply, one_mul, expertLoss_exp3HedgeLosses]

private theorem roundLoss_exp (η : ℝ) (S v : Fin k → ℝ) :
    roundLoss (fun j ↦ Real.exp (-η * S j)) v = ∑ j, exp3HedgeProb η S j * v j := by
  simp only [roundLoss, total, exp3HedgeProb, sum_div]
  exact sum_congr rfl fun j _ ↦ by ring

private theorem roundSq_exp (η : ℝ) (S v : Fin k → ℝ) :
    roundSq (fun j ↦ Real.exp (-η * S j)) v = ∑ j, exp3HedgeProb η S j * v j ^ 2 := by
  simp only [roundSq, total, exp3HedgeProb, sum_div]
  exact sum_congr rfl fun j _ ↦ by ring

/- For positive weights `p` and the sampled arm `i`, the `p`-weighted sum of the estimates
`lossEst p l i j` over the arms `j` is `l i`, and that of their squares is `l i ^ 2 / p i`. -/
private theorem sum_mul_lossEst (p l : Fin k → ℝ) (hp : ∀ j, 0 < p j) (i : Fin k) :
    ∑ j, p j * lossEst p l i j = l i := by
  rw [sum_eq_single i (fun j _ hj ↦ by rw [lossEst, ite_eq_right (Ne.symm hj), mul_zero])
    (fun h ↦ absurd (mem_univ i) h), lossEst, ite_eq_left rfl, mul_div_cancel₀ _ (hp i).ne']

private theorem sum_mul_lossEst_sq (p l : Fin k → ℝ) (hp : ∀ j, 0 < p j) (i : Fin k) :
    ∑ j, p j * lossEst p l i j ^ 2 = l i ^ 2 / p i := by
  rw [sum_eq_single i (fun j _ hj ↦ by rw [lossEst, ite_eq_right (Ne.symm hj)]; ring)
    (fun h ↦ absurd (mem_univ i) h), lossEst, ite_eq_left rfl]
  have := (hp i).ne'
  field_simp

/- The loss of Hedge on the estimates along `a` is the loss of the arms `a`. -/
private theorem algLoss_exp3HedgeLosses [NeZero k] (η : ℝ) :
    ∀ {n : ℕ} (x : Fin n → Fin k → ℝ) (a : Fin n → Fin k),
      algLoss η (exp3HedgeLosses η x a) (fun _ ↦ 1) = ∑ t, (1 - x t (a t))
  | 0, x, a => by simp [exp3HedgeLosses, algLoss]
  | n + 1, x, a => by
    rw [exp3HedgeLosses, algLoss_append, algLoss_exp3HedgeLosses η (Fin.init x) (Fin.init a),
      weights_exp3HedgeLosses, Fin.sum_univ_castSucc]
    simp only [algLoss, add_zero, roundLoss_exp]
    rw [sum_mul_lossEst _ _ (fun j ↦ exp3HedgeProb_pos η _ j)]
    rfl

/- For rewards at most `1`, the loss estimates are nonnegative. -/
private theorem nonneg_exp3HedgeLosses [NeZero k] (η : ℝ) :
    ∀ {n : ℕ} (x : Fin n → Fin k → ℝ), (∀ t j, x t j ≤ 1) → ∀ a : Fin n → Fin k,
      Hedge.Nonneg (exp3HedgeLosses η x a)
  | 0, x, _, a => by simp [exp3HedgeLosses, Hedge.Nonneg]
  | n + 1, x, hx, a => by
    intro ℓ hℓ j
    rw [exp3HedgeLosses, List.mem_append, List.mem_singleton] at hℓ
    rcases hℓ with hℓ | rfl
    · exact nonneg_exp3HedgeLosses η (Fin.init x) (fun t j ↦ hx _ j) (Fin.init a) ℓ hℓ j
    · unfold lossEst
      split_ifs
      · exact div_nonneg (by linarith [hx (Fin.last n) j]) (exp3HedgeProb_pos η _ j).le
      · exact le_rfl

/- The expectation of a function plus a constant. -/
private theorem expect_add_const {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (p : PMF α) (f : α → ℝ) (c : ℝ) :
    p.expect (fun a ↦ f a + c) = p.expect f + c := by
  have := Fintype.ofFinite α
  have : (fun a ↦ f a + c) = f + fun _ ↦ c := rfl
  rw [this, PMF.expect_add, PMF.expect_const]

/- Unbiasedness: under the action law of Exp3, the total estimated loss of an arm `i` has
expectation `∑_t (1 - x_{t,i})`. -/
private theorem expect_expertLoss_exp3HedgeLosses [NeZero k] (η : ℝ) :
    ∀ {n : ℕ} (x : Fin n → Fin k → ℝ) (i : Fin k),
      (actionLaw (exp3Hedge η) x).expect (fun a ↦ expertLoss i (exp3HedgeLosses η x a)) =
        ∑ t, (1 - x t i)
  | 0, x, i => by simp [exp3HedgeLosses, expertLoss, PMF.expect_const]
  | n + 1, x, i => by
    rw [expect_actionLaw_succ]
    have inner : ∀ a : Fin n → Fin k,
        (exp3Hedge η n (history (Fin.init x) a)).expect
            (fun j ↦ expertLoss i (exp3HedgeLosses η x (Fin.snoc a j))) =
          expertLoss i (exp3HedgeLosses η (Fin.init x) a) + (1 - x (Fin.last n) i) := by
      intro a
      rw [expect_exp3Hedge]
      simp_rw [exp3HedgeLosses_snoc, expertLoss_append_singleton, mul_add, sum_add_distrib,
        ← sum_mul, sum_exp3HedgeProb, one_mul]
      rw [lossEst_expectation _ _ i (exp3HedgeProb_pos η _ i).ne']
    simp_rw [inner]
    rw [expect_add_const, expect_expertLoss_exp3HedgeLosses η (Fin.init x) i,
      Fin.sum_univ_castSucc]
    rfl

/- Under the action law of Exp3, the summed second moments of the loss estimates have
expectation `∑_t ∑_j (1 - x_{t,j}) ^ 2`. -/
private theorem expect_algSq_exp3HedgeLosses [NeZero k] (η : ℝ) :
    ∀ {n : ℕ} (x : Fin n → Fin k → ℝ),
      (actionLaw (exp3Hedge η) x).expect
          (fun a ↦ algSq η (exp3HedgeLosses η x a) (fun _ ↦ 1)) =
        ∑ t, ∑ j, (1 - x t j) ^ 2
  | 0, x => by simp [exp3HedgeLosses, algSq, PMF.expect_const]
  | n + 1, x => by
    rw [expect_actionLaw_succ]
    have inner : ∀ a : Fin n → Fin k,
        (exp3Hedge η n (history (Fin.init x) a)).expect
            (fun j ↦ algSq η (exp3HedgeLosses η x (Fin.snoc a j)) (fun _ ↦ 1)) =
          algSq η (exp3HedgeLosses η (Fin.init x) a) (fun _ ↦ 1) +
            ∑ j, (1 - x (Fin.last n) j) ^ 2 := by
      intro a
      have hp := fun j ↦ exp3HedgeProb_pos η (exp3HedgeEst η n (history (Fin.init x) a)) j
      rw [expect_exp3Hedge]
      simp_rw [exp3HedgeLosses_snoc, algSq_append, weights_exp3HedgeLosses]
      simp only [algSq, add_zero, roundSq_exp, sum_mul_lossEst_sq _ _ hp]
      simp only [mul_add, sum_add_distrib, ← sum_mul, sum_exp3HedgeProb, one_mul]
      congr 1
      exact sum_congr rfl fun j _ ↦ by
        have := (hp j).ne'
        field_simp
    simp_rw [inner]
    rw [expect_add_const, expect_algSq_exp3HedgeLosses η (Fin.init x), Fin.sum_univ_castSucc]
    rfl

/- For every `η > 0` and rewards in `[0, 1]`, the regret of Exp3 is at most
`log k / η + η M` and at most `log k / η + η M / 2`, with `M = ∑_t ∑_j (1 - x_{t,j}) ^ 2`. -/
theorem regret_exp3Hedge_le_of_pos [NeZero k] {η : ℝ} (hη : 0 < η) {n : ℕ}
    (x : Fin n → Fin k → ℝ) (hx : ∀ t i, x t i ∈ Set.Icc (0 : ℝ) 1) :
    regret (exp3Hedge η) x ≤ Real.log k / η + η * ∑ t, ∑ j, (1 - x t j) ^ 2 ∧
      regret (exp3Hedge η) x ≤ Real.log k / η + η / 2 * ∑ t, ∑ j, (1 - x t j) ^ 2 := by
  obtain ⟨i, -, hi⟩ := exists_mem_eq_inf' univ_nonempty (fun i ↦ ∑ t, (1 - x t i))
  have hb := nonneg_exp3HedgeLosses η x (fun t j ↦ (hx t j).2)
  have key : ∀ c : ℝ, (∀ a, ∑ t, (1 - x t (a t)) ≤ expertLoss i (exp3HedgeLosses η x a) +
      c * algSq η (exp3HedgeLosses η x a) (fun _ ↦ 1) + Real.log k / η) →
      regret (exp3Hedge η) x ≤ Real.log k / η + c * ∑ t, ∑ j, (1 - x t j) ^ 2 := by
    intro c hc
    have hE := PMF.expect_le_expect (p := actionLaw (exp3Hedge η) x) hc
    have hsplit : (fun a ↦ expertLoss i (exp3HedgeLosses η x a) +
        c * algSq η (exp3HedgeLosses η x a) (fun _ ↦ 1)) =
        (fun a ↦ expertLoss i (exp3HedgeLosses η x a)) +
          fun a ↦ c * algSq η (exp3HedgeLosses η x a) (fun _ ↦ 1) := rfl
    rw [expect_add_const, hsplit, PMF.expect_add, PMF.expect_const_mul,
      expect_expertLoss_exp3HedgeLosses, expect_algSq_exp3HedgeLosses] at hE
    rw [regret_eq_expect_sub_inf', hi]
    linarith
  refine ⟨key η fun a ↦ ?_, key (η / 2) fun a ↦ ?_⟩
  · have := algLoss_le_sq hη (exp3HedgeLosses η x a) (hb a) i
    rwa [algLoss_exp3HedgeLosses] at this
  · have := algLoss_le_half_sq hη (exp3HedgeLosses η x a) (hb a) i
    rwa [algLoss_exp3HedgeLosses] at this

/-- **Regret of Exp3 for adversarial bandits.** Let $k \ge 2$ be a number of arms, $n \ge 1$ a
horizon and $x \in [0,1]^{n \times k}$ the reward table of an oblivious adversarial bandit. For a
learning rate $\eta > 0$, Exp3 is the policy that, in round $t$ and at the history
$h = (a_1, r_1, \dots, a_{t-1}, r_{t-1})$ of the arms chosen and the rewards observed in the
earlier rounds, chooses arm $j$ with probability

$$P_t(j \mid h) =
  \frac{\exp\big(-\eta \sum_{s < t} \hat Y_s(j)\big)}
    {\sum_{l=1}^k \exp\big(-\eta \sum_{s < t} \hat Y_s(l)\big)},
\qquad
\hat Y_s(j) =
  \frac{\mathbb{1}[a_s = j]\,(1 - r_s)}{P_s(j \mid a_1, r_1, \dots, a_{s-1}, r_{s-1})}.$$

This defines $P_t$ by recursion on $t$: $P_1$ is uniform, and every probability $P_s(j \mid \cdot)$
is positive, so the importance-weighted loss estimates $\hat Y_s(j)$ are well defined. Then the
regret $R_n$ of Exp3 on $x$ satisfies

$$R_n \le 2\sqrt{nk \log k} \quad \text{for } \eta = \sqrt{\log(k)/(nk)}, \qquad
R_n \le \sqrt{2nk \log k} \quad \text{for } \eta = \sqrt{2\log(k)/(nk)},$$

where $\log$ is the real logarithm and $\sqrt{\cdot}$ the real square root.

The source writes Exp3 with the reward estimates $\hat X_s(j) = 1 - \hat Y_s(j)$, choosing arm $j$
with probability proportional to $\exp(\eta \hat S_{t-1,j})$, where
$\hat S_{t-1,j} = \sum_{s < t} \hat X_s(j)$ (Eq. (11.7) and Algorithm 9). As
$\hat S_{t-1,j} = (t - 1) - \sum_{s < t} \hat Y_s(j)$, the factor $e^{\eta(t-1)}$ cancels and the
two distributions agree. The hypotheses $k \ge 2$ and $n \ge 1$ make the two learning rates
positive; with one arm or no rounds the regret is $0$. The proof gives
$R_n \le \log(k)/\eta + \eta n k$ and $R_n \le \log(k)/\eta + \eta n k / 2$ for every $\eta > 0$;
the two learning rates minimize these bounds.

In Lean, Exp3 with learning rate `η` is `exp3Hedge η`: at a history `h` of `t` rounds it chooses
the arm `j` with probability `exp3HedgeProb η (exp3HedgeEst η t h) j`, where `exp3HedgeEst η t h`
holds the sums `∑_{s<t} Ŷ_s`. The regret is `regret`, with the expectation under the action law of
the policy on `x` (`actionLaw`); the instance `NeZero k`, which `regret` and `exp3Hedge` need,
follows from `2 ≤ k`. The bounds for every `η > 0` are `regret_exp3Hedge_le_of_pos`, with
`∑_t ∑_j (1 - x_{t,j}) ^ 2 ≤ n k` in place of `n k`. Rounds and arms are counted from `0`. -/
theorem regret_exp3Hedge_le [NeZero k] (hk : 2 ≤ k) {n : ℕ} (hn : 1 ≤ n)
    (x : Fin n → Fin k → ℝ) (hx : ∀ t i, x t i ∈ Set.Icc (0 : ℝ) 1) :
    regret (exp3Hedge (√(Real.log k / (n * k)))) x ≤ 2 * √(n * k * Real.log k) ∧
      regret (exp3Hedge (√(2 * Real.log k / (n * k)))) x ≤ √(2 * n * k * Real.log k) := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hL : 0 < Real.log k := Real.log_pos (by linarith)
  have hN : (0 : ℝ) < n * k := mul_pos (by linarith) (by linarith)
  have hM : ∑ t, ∑ j, (1 - x t j) ^ 2 ≤ (n : ℝ) * k := by
    calc ∑ t, ∑ j, (1 - x t j) ^ 2 ≤ ∑ _t : Fin n, ∑ _j : Fin k, (1 : ℝ) :=
          Finset.sum_le_sum fun t _ ↦ Finset.sum_le_sum fun j _ ↦ by
            nlinarith [(hx t j).1, (hx t j).2]
      _ = n * k := by simp
  constructor
  · set s := √(n * k * Real.log k) with hs
    have hs0 : 0 < s := Real.sqrt_pos.2 (by positivity)
    have hss : s ^ 2 = n * k * Real.log k := Real.sq_sqrt (by positivity)
    have hη : √(Real.log k / (n * k)) = s / (n * k) := by
      rw [show Real.log k / (n * k) = (s / (n * k)) ^ 2 by
        rw [div_pow, hss]
        field_simp]
      exact Real.sqrt_sq (by positivity)
    have hη0 : 0 < s / (n * k) := div_pos hs0 hN
    obtain ⟨h1, -⟩ := regret_exp3Hedge_le_of_pos hη0 x hx
    have hLη : Real.log k / (s / (n * k)) = s := by
      rw [div_div_eq_mul_div, div_eq_iff hs0.ne']
      nlinarith [hss]
    have hηN : s / (n * k) * (n * k) = s := div_mul_cancel₀ _ hN.ne'
    rw [hη]
    nlinarith [mul_le_mul_of_nonneg_left hM hη0.le]
  · set s := √(2 * n * k * Real.log k) with hs
    have hs0 : 0 < s := Real.sqrt_pos.2 (by positivity)
    have hss : s ^ 2 = 2 * n * k * Real.log k := Real.sq_sqrt (by positivity)
    have hη : √(2 * Real.log k / (n * k)) = s / (n * k) := by
      rw [show 2 * Real.log k / (n * k) = (s / (n * k)) ^ 2 by
        rw [div_pow, hss]
        field_simp]
      exact Real.sqrt_sq (by positivity)
    have hη0 : 0 < s / (n * k) := div_pos hs0 hN
    obtain ⟨-, h2⟩ := regret_exp3Hedge_le_of_pos hη0 x hx
    have hLη : Real.log k / (s / (n * k)) = s / 2 := by
      rw [div_div_eq_mul_div, div_eq_iff hs0.ne']
      nlinarith [hss]
    have hηN : s / (n * k) / 2 * (n * k) = s / 2 := by
      field_simp
    rw [hη]
    nlinarith [mul_le_mul_of_nonneg_left hM (div_pos hη0 two_pos).le]

end Cslib.MachineLearning.Bandit.Adversarial
