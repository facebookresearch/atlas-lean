/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.SignalingBeliefs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# A worked two-type signaling game: beliefs, Bayes consistency and incentives

Chance draws the sender's type: `high` (`0`) with probability `1/3`, `low` (`1`) with
probability `2/3`. The sender observes its type and sends `a` (`0`), `b` (`1`) or `z` (`2`).
The receiver observes only the message and chooses `accept` (`0`) or `reject` (`1`).

* Sender payoff at `(t, m, r)`: `acceptValue t` if `r = accept`, else `0`, minus
  `messageCost t m`, with `acceptValue = (3, 2)` and costs `(3, 0, 1)` for `high` and
  `(2, 0, 1)` for `low`.
* Receiver payoff: accepting `high` pays `1`, accepting `low` pays `-1`, rejecting pays `0`.

Strategies: `high` sends `a` with probability `3/4` and `b` with `1/4`; `low` sends `a` with
`1/4` and `b` with `3/4`; nobody sends `z`. The receiver accepts after `a` and rejects after `b`
and `z`. The information set after `a` has histories `(high, a)` and `(low, a)` with reach
probabilities `1/4` and `1/6`; the unique Bayes-consistent belief there gives `(high, a)` weight
`3/5` (the exercise: prior `1/3`, likelihoods `3/4` versus `1/4`). After `b` the weight on
`(high, b)` is `1/7`. Message `z` is an impossible signal: its information set has zero reach,
the Bayes condition is silent there, and the totalized quotient is not a belief. The receiver's
response after `z` is prescribed by `rho` (reject), and Bayes' rule says nothing about the belief
there; the assessment is a weak PBE exactly when the off-path belief at `z` gives `(high, z)`
weight at most `1/2`, which is what makes the prescribed response optimal.

Regressions at the end show what the sender-row hypothesis buys: unit-sum but signed rows can
cancel to zero weight with no consistent assignment, or give positive evidence whose normalized
update is not a distribution; and the perturbation helpers, which are total functions, can leave
the probability range outside `0 < δ ≤ 1`, as at `δ = 3` with `q = (1, 0)`.
-/

@[expose] public section

namespace MathlibExtTest.GameTheory.SignalingBeliefs

open MathlibExt.GameTheory MathlibExt.Probability.Statistics.Bayesian SignalingGame
open MathlibExt.Probability.FiniteDist

/-- Each type's value of being accepted. -/
noncomputable def acceptValue : Fin 2 → ℝ := ![3, 2]

/-- The cost of each message for each type. -/
noncomputable def messageCost : Fin 2 → Fin 3 → ℝ := ![![3, 0, 1], ![2, 0, 1]]

/-- The two-type signaling game described in the module docstring. -/
noncomputable def game : SignalingGame (Fin 2) (Fin 3) (Fin 2) where
  prior := ![1 / 3, 2 / 3]
  prior_nonneg := by intro t; fin_cases t <;> norm_num
  sum_prior := by norm_num [Fin.sum_univ_two]
  senderPayoff t m r := (if r = 0 then acceptValue t else 0) - messageCost t m
  receiverPayoff t _ r := if r = 0 then (if t = 0 then 1 else -1) else 0

@[simp] theorem game_prior : game.prior = ![1 / 3, 2 / 3] := rfl

@[simp] theorem game_senderPayoff (t : Fin 2) (m : Fin 3) (r : Fin 2) :
    game.senderPayoff t m r = (if r = 0 then acceptValue t else 0) - messageCost t m := rfl

@[simp] theorem game_receiverPayoff (t : Fin 2) (m : Fin 3) (r : Fin 2) :
    game.receiverPayoff t m r = if r = 0 then (if t = 0 then 1 else -1) else 0 := rfl

/-- The sender's behavior strategy: row `t` is the law of type `t`'s message. -/
noncomputable def sigma : Fin 2 → Fin 3 → ℝ := ![![3 / 4, 1 / 4, 0], ![1 / 4, 3 / 4, 0]]

/-- The receiver's pure strategy: accept after `a`, reject after `b` and `z`. -/
def rho : Fin 3 → Fin 2 := ![0, 1, 1]

/-- The belief system: Bayes beliefs after `a` and `b`, and an off-path belief `q` after `z`. -/
noncomputable def beliefs (q : Fin 2 → ℝ) : Fin 3 → Fin 2 → ℝ :=
  ![![3 / 5, 2 / 5], ![1 / 7, 6 / 7], q]

theorem sigma_isSenderStrategy : IsSenderStrategy sigma := by
  intro t
  fin_cases t
  · exact ⟨by intro m; fin_cases m <;> norm_num [sigma], by norm_num [sigma, Fin.sum_univ_three]⟩
  · exact ⟨by intro m; fin_cases m <;> norm_num [sigma], by norm_num [sigma, Fin.sum_univ_three]⟩

/-! ### Reach probabilities of histories and information sets -/

theorem reach_high_a : game.reach sigma (0, 0) = 1 / 4 := by
  norm_num [reach, sigma]

theorem reach_low_a : game.reach sigma (1, 0) = 1 / 6 := by
  norm_num [reach, sigma]

theorem cellReach_a : game.cellReach sigma 0 = 5 / 12 := by
  rw [cellReach_eq_finiteEvidence]
  norm_num [finiteEvidence, sigma, Fin.sum_univ_two]

theorem cellReach_b : game.cellReach sigma 1 = 7 / 12 := by
  rw [cellReach_eq_finiteEvidence]
  norm_num [finiteEvidence, sigma, Fin.sum_univ_two]

/-- Message `z` is an impossible signal: its information set has zero reach. -/
theorem cellReach_z : game.cellReach sigma 2 = 0 := by
  rw [cellReach_eq_finiteEvidence]
  norm_num [finiteEvidence, sigma, Fin.sum_univ_two]

/-! ### The exercise: prior `1/3`, likelihoods `3/4` versus `1/4`, posterior `3/5` -/

/-- The bare Bayes computation behind the exercise. -/
theorem exercise_posterior : finitePosterior ![1 / 3, 2 / 3] ![3 / 4, 1 / 4] 0 = (3 / 5 : ℝ) := by
  norm_num [finitePosterior, finiteEvidence, Fin.sum_univ_two]

theorem finitePosterior_a :
    (finitePosterior game.prior fun t => sigma t 0) = ![3 / 5, 2 / 5] := by
  funext t
  fin_cases t <;> norm_num [finitePosterior, finiteEvidence, sigma, Fin.sum_univ_two]

theorem finitePosterior_b :
    (finitePosterior game.prior fun t => sigma t 1) = ![1 / 7, 6 / 7] := by
  funext t
  fin_cases t <;> norm_num [finitePosterior, finiteEvidence, sigma, Fin.sum_univ_two]

/-- At the information set after `a`, the Bayes-consistent beliefs over its histories are
exactly `(high, a) ↦ 3/5`, `(low, a) ↦ 2/5`. -/
theorem isBayesConsistentAt_a_iff (μ : Fin 2 → ℝ) :
    game.IsBayesConsistentAt sigma 0 μ ↔ μ = ![3 / 5, 2 / 5] := by
  rw [isBayesConsistentAt_iff_eq_finitePosterior _ _ (by rw [cellReach_a]; norm_num),
    finitePosterior_a]

theorem isBayesConsistentAt_b_iff (μ : Fin 2 → ℝ) :
    game.IsBayesConsistentAt sigma 1 μ ↔ μ = ![1 / 7, 6 / 7] := by
  rw [isBayesConsistentAt_iff_eq_finitePosterior _ _ (by rw [cellReach_b]; norm_num),
    finitePosterior_b]

/-- The mass identity at the history `(high, a)`: `3/5 * 5/12 = 1/4`. -/
theorem mass_identity_high_a :
    beliefs ![1 / 2, 1 / 2] 0 0 * game.cellReach sigma 0 = game.reach sigma (0, 0) := by
  rw [cellReach_a, reach_high_a]
  norm_num [beliefs]

/-- The same `3/5` by conditioning the law of the receiver's decision history on the
information set after `a` with `PMF.filter`. -/
theorem historyLaw_filter_high_a :
    (game.historyLaw sigma_isSenderStrategy).filter ↑(infoSet (T := Fin 2) (0 : Fin 3))
        (game.exists_mem_support_historyLaw sigma_isSenderStrategy
          (by rw [cellReach_a]; norm_num)) (0, 0) = ENNReal.ofReal (3 / 5) := by
  rw [historyLaw_filter_apply _ _ (by rw [cellReach_a]; norm_num), finitePosterior_a]
  norm_num

/-- `PMF.filter` cannot condition on the impossible signal `z`: no history of its information set
has positive probability. -/
theorem not_exists_mem_support_z :
    ¬ ∃ h ∈ (↑(infoSet (T := Fin 2) (2 : Fin 3)) : Set (Fin 2 × Fin 3)),
      h ∈ (game.historyLaw sigma_isSenderStrategy).support :=
  game.not_exists_mem_support_historyLaw sigma_isSenderStrategy cellReach_z

/-- Negative control: the prior is not the belief after `a`; the signal is informative. -/
theorem not_isBayesConsistentAt_a_prior : ¬ game.IsBayesConsistentAt sigma 0 game.prior := by
  rw [isBayesConsistentAt_a_iff]
  intro h
  have := congrFun h 0
  norm_num at this

/-! ### The impossible signal `z` -/

/-- At `z` the totalized quotient is the zero function, not a belief. -/
theorem not_isBelief_finitePosterior_z :
    ¬ IsDist (finitePosterior game.prior fun t => sigma t 2) :=
  game.not_isBelief_finitePosterior_of_cellReach_eq_zero sigma cellReach_z

/-- At `z` the Bayes condition is silent: a belief with full weight on `(high, z)` is
consistent, so no history is forced to have zero belief. -/
theorem isBayesConsistentAt_z (μ : Fin 2 → ℝ) : game.IsBayesConsistentAt sigma 2 μ :=
  game.isBayesConsistentAt_of_cellReach_eq_zero sigma_isSenderStrategy cellReach_z μ

/-- The impossible signal has no Bayes posterior: consistent beliefs at `z` are not unique. -/
theorem not_existsUnique_belief_z :
    ¬ ∃! μ : Fin 2 → ℝ, IsDist μ ∧ game.IsBayesConsistentAt sigma 2 μ := by
  rintro ⟨μ, -, huniq⟩
  have h0 := huniq ![1, 0]
    ⟨⟨by intro t; fin_cases t <;> norm_num, by norm_num [Fin.sum_univ_two]⟩,
      isBayesConsistentAt_z _⟩
  have h1 := huniq ![0, 1]
    ⟨⟨by intro t; fin_cases t <;> norm_num, by norm_num [Fin.sum_univ_two]⟩,
      isBayesConsistentAt_z _⟩
  have := congrFun (h0.trans h1.symm) 0
  norm_num at this

/-! ### Incentive comparisons -/

theorem senderValue_high : game.senderValue sigma rho 0 = 0 := by
  norm_num [senderValue, sigma, rho, acceptValue, messageCost, Fin.sum_univ_three]

theorem senderValue_low : game.senderValue sigma rho 1 = 0 := by
  norm_num [senderValue, sigma, rho, acceptValue, messageCost, Fin.sum_univ_three]

/-- `high` is indifferent between its two messages: `a` then accept, `b` then reject. -/
theorem high_indifferent :
    game.senderPayoff 0 0 (rho 0) = 0 ∧ game.senderPayoff 0 1 (rho 1) = 0 := by
  norm_num [rho, acceptValue, messageCost]

/-- `low` is indifferent between its two messages. -/
theorem low_indifferent :
    game.senderPayoff 1 0 (rho 0) = 0 ∧ game.senderPayoff 1 1 (rho 1) = 0 := by
  norm_num [rho, acceptValue, messageCost]

/-- Deviating to `z` strictly loses for both types when `z` is rejected. -/
theorem deviation_z_loses :
    game.senderPayoff 0 2 (rho 2) = -1 ∧ game.senderPayoff 1 2 (rho 2) = -1 := by
  norm_num [rho, acceptValue, messageCost]

/-- After `a` accepting earns `1/5` against `0` for rejecting. -/
theorem receiver_a : game.receiverValue (beliefs ![1 / 2, 1 / 2] 0) 0 0 = 1 / 5 ∧
    game.receiverValue (beliefs ![1 / 2, 1 / 2] 0) 0 1 = 0 := by
  norm_num [receiverValue, beliefs, Fin.sum_univ_two]

/-- After `b` accepting earns `-5/7` against `0` for rejecting. -/
theorem receiver_b : game.receiverValue (beliefs ![1 / 2, 1 / 2] 1) 1 0 = -5 / 7 ∧
    game.receiverValue (beliefs ![1 / 2, 1 / 2] 1) 1 1 = 0 := by
  norm_num [receiverValue, beliefs, Fin.sum_univ_two]

/-- After `z`, under belief `q`, accepting earns `q high - q low`, rejecting earns `0`. -/
theorem receiver_z (q : Fin 2 → ℝ) : game.receiverValue (beliefs q 2) 2 0 = q 0 - q 1 ∧
    game.receiverValue (beliefs q 2) 2 1 = 0 := by
  norm_num [receiverValue, beliefs, Fin.sum_univ_two]
  ring

/-! ### The equilibrium and its off-path boundary -/

/-- The assessment is a weak PBE exactly when the off-path belief at `z` gives `(high, z)`
weight at most `1/2`. Bayes' rule leaves the belief at `z` free; the bound is what makes the
response prescribed there, reject, optimal. -/
theorem isWeakPBE_iff (q : Fin 2 → ℝ) (hq : IsDist q) :
    game.IsWeakPBE sigma rho (beliefs q) ↔ q 0 ≤ 1 / 2 := by
  have hq1 : q 0 + q 1 = 1 := by simpa [Fin.sum_univ_two] using hq.2
  constructor
  · intro hE
    have h := hE.receiver_optimal 2 0
    rw [(receiver_z q).1] at h
    have h' : game.receiverValue (beliefs q 2) 2 (rho 2) = 0 := (receiver_z q).2
    rw [h'] at h
    linarith
  · intro h
    refine ⟨sigma_isSenderStrategy, ?_, ?_, ?_, ?_⟩
    · intro t m
      fin_cases t <;> fin_cases m <;>
        norm_num [senderValue, sigma, rho, acceptValue, messageCost, Fin.sum_univ_three]
    · intro m r
      fin_cases m <;> fin_cases r <;>
        norm_num [receiverValue, beliefs, rho, Fin.sum_univ_two]
      linarith
    · intro m
      fin_cases m
      · exact ⟨by intro t; fin_cases t <;> norm_num [beliefs],
          by norm_num [beliefs, Fin.sum_univ_two]⟩
      · exact ⟨by intro t; fin_cases t <;> norm_num [beliefs],
          by norm_num [beliefs, Fin.sum_univ_two]⟩
      · simpa [beliefs] using hq
    · intro m
      fin_cases m
      · simpa [beliefs] using (isBayesConsistentAt_a_iff _).2 rfl
      · simpa [beliefs] using (isBayesConsistentAt_b_iff _).2 rfl
      · exact isBayesConsistentAt_z _

/-- Nonvacuity: with the uniform off-path belief the assessment is a weak PBE. -/
theorem isWeakPBE_uniform : game.IsWeakPBE sigma rho (beliefs ![1 / 2, 1 / 2]) :=
  (isWeakPBE_iff _ ⟨by intro t; fin_cases t <;> norm_num, by norm_num [Fin.sum_univ_two]⟩).2
    (by norm_num)

/-- Off-path boundary: a belief at `z` favoring `high` breaks the assessment, although Bayes
consistency is silent there. -/
theorem not_isWeakPBE_offPath_high : ¬ game.IsWeakPBE sigma rho (beliefs ![3 / 4, 1 / 4]) := by
  rw [isWeakPBE_iff _ ⟨by intro t; fin_cases t <;> norm_num, by norm_num [Fin.sum_univ_two]⟩]
  norm_num

/-- In any weak PBE with this sender strategy, the receiver's beliefs on path are forced. -/
theorem belief_forced (ρ : Fin 3 → Fin 2) (μ : Fin 3 → Fin 2 → ℝ)
    (hE : game.IsWeakPBE sigma ρ μ) : μ 0 = ![3 / 5, 2 / 5] ∧ μ 1 = ![1 / 7, 6 / 7] :=
  ⟨(isBayesConsistentAt_a_iff _).1 (hE.bayes 0), (isBayesConsistentAt_b_iff _).1 (hE.bayes 1)⟩

/-- If the receiver accepted after `z`, `high` would gain `2` by sending `z`: no belief system
makes that assessment a weak PBE. -/
theorem not_isWeakPBE_accept_z (μ : Fin 3 → Fin 2 → ℝ) :
    ¬ game.IsWeakPBE sigma ![0, 1, 0] μ := by
  intro hE
  have h := hE.sender_optimal 0 2
  norm_num [senderValue, sigma, acceptValue, messageCost, Fin.sum_univ_three] at h

/-- No mixed deviation helps `high` in the equilibrium. -/
theorem high_no_mixed_deviation (σ' : Fin 2 → Fin 3 → ℝ)
    (hσ' : (∀ m, 0 ≤ σ' 0 m) ∧ ∑ m, σ' 0 m = 1) :
    game.senderValue σ' rho 0 ≤ 0 :=
  senderValue_high ▸ isWeakPBE_uniform.senderValue_le 0 hσ'

/-! ### On-path consistency versus limits of completely mixed strategies -/

/-- **Likelihood identity.** For any `ε > 0` and any belief `q`, likelihoods proportional to
`ε * q t / prior t` have Bayes posterior `q`. This is an algebraic identity and says nothing about
whether these numbers are probabilities; `tremble_weight_lt_one` guarantees that for
`0 < ε < 1/3`. It does not by itself supply a sequence of completely mixed strategies:
`trembleSigma` below builds one whose posteriors at `z` converge to `q`, boundary beliefs such as
`(1, 0)` included. -/
theorem finitePosterior_likelihood_div_prior (q : Fin 2 → ℝ) (hq : IsDist q) (ε : ℝ)
    (hε : 0 < ε) : (finitePosterior game.prior fun t => ε * (q t / game.prior t)) = q := by
  have hq1 : q 0 + q 1 = 1 := by simpa [Fin.sum_univ_two] using hq.2
  have hE : finiteEvidence game.prior (fun t => ε * (q t / game.prior t)) = ε := by
    simp only [finiteEvidence, Fin.sum_univ_two, game_prior]
    norm_num
    linear_combination ε * hq1
  funext t
  rw [finitePosterior, hE]
  fin_cases t <;> simp <;> field_simp

/-- For the boundary belief `(1, 0)` the likelihood of `high` is `3 * ε`. -/
theorem likelihood_div_prior_boundary (ε : ℝ) :
    ε * ((![1, 0] : Fin 2 → ℝ) 0 / game.prior 0) = 3 * ε := by
  norm_num
  ring

theorem prior_ge_third (t : Fin 2) : 1 / 3 ≤ game.prior t := by
  fin_cases t <;> norm_num

theorem sigma_pos_ab (t : Fin 2) : 0 < sigma t 0 ∧ 0 < sigma t 1 := by
  fin_cases t <;> norm_num [sigma]

/-- With `0 < ε < 1/3` every likelihood `ε * q t / prior t` lies in `[0, 1)`. -/
theorem tremble_weight_lt_one (q : Fin 2 → ℝ) (hq : IsDist q) {ε : ℝ} (hε : 0 < ε)
    (hε3 : ε < 1 / 3) (t : Fin 2) :
    0 ≤ ε * (q t / game.prior t) ∧ ε * (q t / game.prior t) < 1 := by
  have hp := prior_ge_third t
  have hp0 : 0 < game.prior t := by linarith
  have hqt : q t ≤ 1 := hq.2 ▸ Finset.single_le_sum (fun i _ => hq.1 i) (Finset.mem_univ t)
  have hdiv : q t / game.prior t ≤ 3 := by
    rw [div_le_iff₀ hp0]
    nlinarith [hq.1 t]
  have hnn : 0 ≤ q t / game.prior t := div_nonneg (hq.1 t) hp0.le
  refine ⟨mul_nonneg hε.le hnn, ?_⟩
  have := mul_le_mul_of_nonneg_left hdiv hε.le
  linarith

/-- The mixture `(1 - δ) q + δ · uniform`. This is a total function of any `q` and `δ`; it is
guaranteed to be a positive belief when `q` is a belief and `0 < δ ≤ 1` (`isBelief_mixBelief`). -/
noncomputable def mixBelief (q : Fin 2 → ℝ) (δ : ℝ) (t : Fin 2) : ℝ :=
  (1 - δ) * q t + δ / 2

/-- The weight with which type `t` trembles to `z`. A total function; it is guaranteed to be a
probability in `(0, 1)` when `q` is a belief and `0 < δ ≤ 1` (`trembleZ_pos_lt`). -/
noncomputable def trembleZ (q : Fin 2 → ℝ) (δ : ℝ) (t : Fin 2) : ℝ :=
  δ / 4 * (mixBelief q δ t / game.prior t)

/-- A perturbation of `sigma`: type `t` sends `z` with weight `trembleZ q δ t` and otherwise
follows `sigma`. A total function; it is guaranteed to be a completely mixed sender strategy
when `q` is a belief and `0 < δ ≤ 1` (`trembleSigma_completelyMixed`). -/
noncomputable def trembleSigma (q : Fin 2 → ℝ) (δ : ℝ) (t : Fin 2) (m : Fin 3) : ℝ :=
  if m = 2 then trembleZ q δ t else (1 - trembleZ q δ t) * sigma t m

theorem isBelief_mixBelief {q : Fin 2 → ℝ} (hq : IsDist q) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) : IsDist (mixBelief q δ) ∧ ∀ t, 0 < mixBelief q δ t := by
  have hq1 : q 0 + q 1 = 1 := by simpa [Fin.sum_univ_two] using hq.2
  have hpos : ∀ t, 0 < mixBelief q δ t := fun t => by
    unfold mixBelief; nlinarith [hq.1 t]
  refine ⟨⟨fun t => (hpos t).le, ?_⟩, hpos⟩
  simp only [mixBelief, Fin.sum_univ_two]
  linear_combination (1 - δ) * hq1

theorem trembleZ_pos_lt {q : Fin 2 → ℝ} (hq : IsDist q) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (t : Fin 2) : 0 < trembleZ q δ t ∧ trembleZ q δ t < 1 := by
  obtain ⟨hb, hpos⟩ := isBelief_mixBelief hq hδ hδ1
  have hw := tremble_weight_lt_one (mixBelief q δ) hb (ε := δ / 4) (by positivity)
    (by linarith) t
  have hp0 : 0 < game.prior t := by linarith [prior_ge_third t]
  exact ⟨mul_pos (by positivity) (div_pos (hpos t) hp0), hw.2⟩

/-- For `0 < δ ≤ 1` the perturbation is a completely mixed sender strategy. -/
theorem trembleSigma_completelyMixed {q : Fin 2 → ℝ} (hq : IsDist q) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) : IsSenderStrategy (trembleSigma q δ) ∧ ∀ t m, 0 < trembleSigma q δ t m := by
  have hpos : ∀ t m, 0 < trembleSigma q δ t m := by
    intro t m
    obtain ⟨h0, h1⟩ := trembleZ_pos_lt hq hδ hδ1 t
    obtain ⟨s0, s1⟩ := sigma_pos_ab t
    unfold trembleSigma
    split_ifs with hm
    · exact h0
    · have hm' : m = 0 ∨ m = 1 := by revert hm; fin_cases m <;> decide
      rcases hm' with rfl | rfl
      · exact mul_pos (by linarith) s0
      · exact mul_pos (by linarith) s1
  refine ⟨fun t => ⟨fun m => (hpos t m).le, ?_⟩, hpos⟩
  fin_cases t <;> simp [trembleSigma, sigma, Fin.sum_univ_three] <;> ring

/-- Bayes' rule at `z` under the perturbation gives exactly the positive mixture. -/
theorem finitePosterior_trembleSigma_z {q : Fin 2 → ℝ} (hq : IsDist q) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) :
    (finitePosterior game.prior fun t => trembleSigma q δ t 2) = mixBelief q δ := by
  simpa [trembleSigma, trembleZ] using
    finitePosterior_likelihood_div_prior (mixBelief q δ) (isBelief_mixBelief hq hδ hδ1).1 (δ / 4)
      (by positivity)

/-- The perturbations converge to `sigma` as `δ → 0⁺`. -/
theorem tendsto_trembleSigma (q : Fin 2 → ℝ) (t : Fin 2) (m : Fin 3) :
    Filter.Tendsto (fun δ => trembleSigma q δ t m) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (sigma t m)) := by
  have hc : Continuous fun δ => trembleSigma q δ t m := by
    unfold trembleSigma trembleZ mixBelief
    split_ifs <;> fun_prop
  have h0 : trembleSigma q 0 t m = sigma t m := by
    fin_cases t <;> fin_cases m <;> simp [trembleSigma, trembleZ, mixBelief, sigma]
  exact h0 ▸ (hc.tendsto 0).mono_left nhdsWithin_le_nhds

/-- The Bayes posteriors at `z` along the perturbations converge to the off-path belief `q`,
including a boundary belief such as `(1, 0)`. Only the posterior at `z` and the strategies are
shown to converge here; the on-path posteriors are not treated. -/
theorem tendsto_finitePosterior_trembleSigma_z {q : Fin 2 → ℝ} (hq : IsDist q) (t : Fin 2) :
    Filter.Tendsto (fun δ => finitePosterior game.prior (fun t => trembleSigma q δ t 2) t)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (q t)) := by
  have hev : ∀ᶠ δ in nhdsWithin 0 (Set.Ioi 0),
      finitePosterior game.prior (fun t => trembleSigma q δ t 2) t = mixBelief q δ t := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with δ hδ
    rw [finitePosterior_trembleSigma_z hq hδ.1 hδ.2.le]
  have hc : Continuous fun δ => mixBelief q δ t := by unfold mixBelief; fun_prop
  have h0 : mixBelief q 0 t = q t := by simp [mixBelief]
  exact Filter.Tendsto.congr' (Filter.EventuallyEq.symm hev)
    (h0 ▸ (hc.tendsto 0).mono_left nhdsWithin_le_nhds)

/-- A game with a zero-prior type: type `1` has prior `0`. It fixes the prior and payoffs only;
the sender strategy is `zeroPriorSender`. -/
noncomputable def zeroPriorGame : SignalingGame (Fin 2) (Fin 2) Unit where
  prior := ![1, 0]
  prior_nonneg := by intro t; fin_cases t <;> norm_num
  sum_prior := by norm_num [Fin.sum_univ_two]
  senderPayoff _ _ _ := 0
  receiverPayoff _ _ _ := 0

/-- A sender strategy for `zeroPriorGame`: both types send message `0`, so message `1` is never
sent. -/
noncomputable def zeroPriorSender : Fin 2 → Fin 2 → ℝ := fun _ m => if m = 0 then 1 else 0

theorem zeroPriorSender_isSenderStrategy : IsSenderStrategy zeroPriorSender :=
  fun _ => ⟨fun m => by unfold zeroPriorSender; split_ifs <;> norm_num,
    by simp [zeroPriorSender]⟩

theorem zeroPrior_cellReach_one : zeroPriorGame.cellReach zeroPriorSender 1 = 0 := by
  rw [cellReach_eq_finiteEvidence]
  norm_num [finiteEvidence, zeroPriorSender, zeroPriorGame, Fin.sum_univ_two]

/-- On-path consistency admits full weight on the zero-prior history `(1, 1)`. -/
theorem zeroPrior_offPath_full_weight :
    IsDist ![0, 1] ∧ zeroPriorGame.IsBayesConsistentAt zeroPriorSender 1 ![0, 1] :=
  ⟨⟨by intro t; fin_cases t <;> norm_num, by norm_num [Fin.sum_univ_two]⟩,
    zeroPriorGame.isBayesConsistentAt_of_cellReach_eq_zero zeroPriorSender_isSenderStrategy
      zeroPrior_cellReach_one _⟩

/-- Every completely mixed sender strategy gives posterior `(1, 0)` after message `1`, so no
limit of completely mixed assessments puts weight on the zero-prior history `(1, 1)`. -/
theorem zeroPrior_completelyMixed_posterior (σ' : Fin 2 → Fin 2 → ℝ)
    (hpos : ∀ t m, 0 < σ' t m) :
    (finitePosterior zeroPriorGame.prior fun t => σ' t 1) = ![1, 0] := by
  have h0 := hpos 0 1
  funext t
  fin_cases t <;> simp [finitePosterior, finiteEvidence, zeroPriorGame, Fin.sum_univ_two, h0.ne']

/-! ### Regressions: signed sender rows and a parameter outside the guaranteed range -/

/-- Equal prior on two types, two messages, trivial payoffs; used with signed sender rows. -/
noncomputable def signedGame : SignalingGame (Fin 2) (Fin 2) Unit where
  prior := ![1 / 2, 1 / 2]
  prior_nonneg := by intro t; fin_cases t <;> norm_num
  sum_prior := by norm_num [Fin.sum_univ_two]
  senderPayoff _ _ _ := 0
  receiverPayoff _ _ _ := 0

@[simp] theorem signedGame_prior : signedGame.prior = ![1 / 2, 1 / 2] := rfl

/-- Rows `(1, 0)` and `(-1, 2)`: each sums to `1`, but the second has a negative entry. -/
noncomputable def cancelRows : Fin 2 → Fin 2 → ℝ := ![![1, 0], ![-1, 2]]

theorem cancelRows_sum (t : Fin 2) : ∑ m, cancelRows t m = 1 := by
  fin_cases t <;> norm_num [cancelRows, Fin.sum_univ_two]

theorem not_isSenderStrategy_cancelRows : ¬ IsSenderStrategy cancelRows := fun h => by
  have := (h 1).1 0
  norm_num [cancelRows] at this

/-- Signed cancellation: under the signed rows `cancelRows`, message `0` has total weight `0`. -/
theorem cellReach_cancelRows : signedGame.cellReach cancelRows 0 = 0 := by
  rw [cellReach_eq_finiteEvidence]
  norm_num [finiteEvidence, cancelRows, Fin.sum_univ_two]

/-- Under the signed rows `cancelRows`, the history `(0, 0)` has nonzero weight `1/2`, although
its information set has total weight `0`. -/
theorem reach_cancelRows : signedGame.reach cancelRows (0, 0) = 1 / 2 := by
  norm_num [SignalingGame.reach, cancelRows]

/-- Under the signed rows `cancelRows`, no assignment is Bayes consistent after message `0`, whose
total weight is `0`: the silence of the zero-weight case needs valid sender rows. -/
theorem not_exists_isBayesConsistentAt_cancelRows :
    ¬ ∃ μ, signedGame.IsBayesConsistentAt cancelRows 0 μ := by
  rintro ⟨μ, h⟩
  have := h (0, 0) (mem_infoSet.2 rfl)
  rw [cellReach_cancelRows, mul_zero, reach_cancelRows] at this
  norm_num at this

/-- Rows `(2, -1)` and `(-1, 2)`: each sums to `1`; the column of message `0` is `(2, -1)`. -/
noncomputable def signedColumnRows : Fin 2 → Fin 2 → ℝ := ![![2, -1], ![-1, 2]]

theorem signedColumnRows_sum (t : Fin 2) : ∑ m, signedColumnRows t m = 1 := by
  fin_cases t <;> norm_num [signedColumnRows, Fin.sum_univ_two]

/-- Message `0` has positive weight `1/2`. -/
theorem cellReach_signedColumn : signedGame.cellReach signedColumnRows 0 = 1 / 2 := by
  rw [cellReach_eq_finiteEvidence]
  norm_num [finiteEvidence, signedColumnRows, Fin.sum_univ_two]

theorem finitePosterior_signedColumn :
    (finitePosterior signedGame.prior fun t => signedColumnRows t 0) = ![2, -1] := by
  funext t
  fin_cases t <;> norm_num [finitePosterior, finiteEvidence, signedColumnRows, Fin.sum_univ_two]

/-- Positive evidence, but the normalized update is not a distribution. -/
theorem not_isDist_finitePosterior_signedColumn :
    ¬ IsDist (finitePosterior signedGame.prior fun t => signedColumnRows t 0) := by
  rw [finitePosterior_signedColumn]
  intro h
  have := h.1 1
  norm_num at this

/-- The algebraic uniqueness still holds: `(2, -1)` is the only consistent assignment. -/
theorem isBayesConsistentAt_signedColumn_iff (μ : Fin 2 → ℝ) :
    signedGame.IsBayesConsistentAt signedColumnRows 0 μ ↔ μ = ![2, -1] := by
  rw [isBayesConsistentAt_iff_eq_finitePosterior _ _ (by rw [cellReach_signedColumn]; norm_num),
    finitePosterior_signedColumn]

/-- An example outside `0 < δ ≤ 1`: at `δ = 3` and `q = (1, 0)` the mixture is `(-1/2, 3/2)`. -/
theorem mixBelief_three : mixBelief ![1, 0] 3 = ![-1 / 2, 3 / 2] := by
  funext t
  fin_cases t <;> norm_num [mixBelief]

/-- At `δ = 3` and `q = (1, 0)` the mixture is not a belief. -/
theorem not_isDist_mixBelief_three : ¬ IsDist (mixBelief ![1, 0] 3) := by
  rw [mixBelief_three]
  intro h
  have := h.1 0
  norm_num at this

/-- At `δ = 3` and `q = (1, 0)` the tremble weight of `high` is `-9/8`. -/
theorem trembleZ_three : trembleZ ![1, 0] 3 0 = -9 / 8 := by
  norm_num [trembleZ, mixBelief]

/-- At `δ = 3` and `q = (1, 0)` the perturbation is not a sender strategy. -/
theorem not_isSenderStrategy_trembleSigma_three : ¬ IsSenderStrategy (trembleSigma ![1, 0] 3) :=
  fun h => by
    have := (h 0).1 2
    simp only [trembleSigma, ↓reduceIte, trembleZ_three] at this
    norm_num at this

end MathlibExtTest.GameTheory.SignalingBeliefs
