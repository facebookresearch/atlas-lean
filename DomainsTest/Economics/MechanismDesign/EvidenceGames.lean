/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.MechanismDesign.EvidenceGames
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for evidence games

With quadratic loss `h t x = -(x - v t)²`, the value of a probability vector `q` is
`∑ t, q t * v t`. In the salary negotiation of the source's first example, three types `0`, `1`
and `2` have values `30`, `60` and `90` and prior probabilities `1/4`, `1/2` and `1/4`, and the
types `0` and `2` can each also claim to be type `1`.

* Each payoff is differentiable, and the value of the set of all types is the prior mean `60`.
* The profile in which types `0` and `1` send message `1` and type `2` sends message `2`, with
  rewards `30`, `50` and `90`, is an equilibrium that satisfies (A0) and (P0), and its outcome gives
  `50`, `50` and `90`.
* Under the posterior after message `1`, the reward `50` maximizes the principal's payoff, the
  source's form of condition (P).
* The vector `(50, 50, 90)` satisfies the incentive constraints, so it is the outcome of a reward
  scheme, while `(40, 50, 90)` is not, since type `0` can claim type `1`.
-/

namespace DomainsTest.Economics.MechanismDesign.EvidenceGames

open Finset Domains.Economics.MechanismDesign.EvidenceGames
  MathlibExt.Analysis.Calculus.SinglePeaked

section Quadratic

variable {T : Type} [Fintype T]

-- Under a probability vector, the average quadratic loss is a downward parabola with vertex at the
-- average value.
private theorem sum_quad_eq (v q : T → ℝ) (hq : ∑ t, q t = 1) (x : ℝ) :
    ∑ t, q t * -(x - v t) ^ 2 =
      -(x - ∑ t, q t * v t) ^ 2 + ((∑ t, q t * v t) ^ 2 - ∑ t, q t * v t ^ 2) := by
  have h : ∀ t, q t * -(x - v t) ^ 2 = -(x ^ 2) * q t + 2 * x * (q t * v t) - q t * v t ^ 2 :=
    fun t => by ring
  simp_rw [h, sum_sub_distrib, sum_add_distrib, ← mul_sum, hq]
  ring

private theorem hasDerivAt_quad (v q : T → ℝ) (hq : ∑ t, q t = 1) (x : ℝ) :
    HasDerivAt (fun y => ∑ t, q t * -(y - v t) ^ 2) (-(2 * (x - ∑ t, q t * v t))) x := by
  set m := ∑ t, q t * v t with hm
  set c := m ^ 2 - ∑ t, q t * v t ^ 2 with hc
  have hf : (fun y => ∑ t, q t * -(y - v t) ^ 2) = fun y => -(y - m) ^ 2 + c :=
    funext (sum_quad_eq v q hq)
  rw [hf]
  have h := (((hasDerivAt_id x).sub_const m).pow 2).neg.add_const c
  convert h using 1 <;> simp

private theorem isSinglePeaked_quad (v q : T → ℝ) (hq : ∑ t, q t = 1) :
    IsSinglePeaked fun x => ∑ t, q t * -(x - v t) ^ 2 := by
  refine ⟨fun x => (hasDerivAt_quad v q hq x).differentiableAt, ∑ t, q t * v t, ?_, ?_, ?_⟩
  · rw [(hasDerivAt_quad v q hq _).deriv]
    ring
  · intro x hx
    rw [(hasDerivAt_quad v q hq x).deriv]
    linarith
  · intro x hx
    rw [(hasDerivAt_quad v q hq x).deriv]
    linarith

private theorem peak_quad (v q : T → ℝ) (hq : ∑ t, q t = 1) :
    peak (fun x => ∑ t, q t * -(x - v t) ^ 2) = ∑ t, q t * v t :=
  peak_eq_of_deriv_eq_zero (isSinglePeaked_quad v q hq) (by
    rw [(hasDerivAt_quad v q hq _).deriv]
    ring)

end Quadratic

-- The values of the three types.
private noncomputable def wage : Fin 3 → ℝ := ![30, 60, 90]

-- Types `0` and `2` can also claim type `1`.
private def claims : Fin 3 → Finset (Fin 3) := ![{0, 1}, {1}, {1, 2}]

-- The salary negotiation with quadratic loss.
private noncomputable def salary : EvidenceGame (Fin 3) where
  prior := ![1 / 4, 1 / 2, 1 / 4]
  prior_pos := by
    intro t
    fin_cases t <;> norm_num
  sum_prior := by
    rw [Fin.sum_univ_three]
    norm_num
  messages := claims
  mem_messages_self := by decide
  mem_messages_trans := by
    intro t s r
    revert t s r
    decide
  payoff t x := -(x - wage t) ^ 2
  isSinglePeaked_mix q hq := isSinglePeaked_quad wage q hq.2

private theorem value_salary {q : Fin 3 → ℝ} (hq : ∑ t, q t = 1) :
    salary.value q = ∑ t, q t * wage t :=
  peak_quad wage q hq

-- Each payoff is differentiable, and the value of the set of all types is the prior mean `60`.
example : Differentiable ℝ (salary.payoff 0) := salary.differentiable_payoff 0

example : salary.setValue univ = 60 := by
  rw [EvidenceGame.setValue, value_salary]
  · norm_num [salary, wage, Fin.sum_univ_three]
  · norm_num [salary, Fin.sum_univ_three]

-- Types `0` and `1` send message `1`, type `2` sends message `2`.
private noncomputable def strat : Fin 3 → Fin 3 → ℝ := ![![0, 1, 0], ![0, 1, 0], ![0, 0, 1]]

-- The rewards of the three messages.
private noncomputable def reward : Fin 3 → ℝ := ![30, 50, 90]

private theorem outcome_reward : salary.outcome reward = ![50, 50, 90] := by
  funext t
  fin_cases t <;>
    simp [EvidenceGame.outcome, salary, claims, reward, Finset.sup'_insert] <;> norm_num

private theorem messageProb_strat (s : Fin 3) :
    salary.messageProb strat s = ![0, 3 / 4, 1 / 4] s := by
  fin_cases s <;>
    norm_num [EvidenceGame.messageProb, MathlibExt.Probability.Statistics.Bayesian.finiteEvidence,
      salary, strat, Fin.sum_univ_three]

private theorem posterior_apply (s t : Fin 3) :
    salary.posterior strat s t = salary.prior t * strat t s / salary.messageProb strat s :=
  rfl

private theorem isStrategy_strat : salary.IsStrategy strat := by
  intro t
  refine ⟨⟨fun s => ?_, ?_⟩, fun s hs => ?_⟩
  · fin_cases t <;> fin_cases s <;> simp [strat]
  · fin_cases t <;> simp [strat, Fin.sum_univ_three]
  · fin_cases t <;> fin_cases s <;> simp [strat] <;> exact hs (by simp [salary, claims])

-- The profile is an equilibrium.
example : salary.IsEquilibrium strat reward := by
  refine ⟨isStrategy_strat, fun t s hts => ?_, fun s hs => ?_⟩
  · rw [outcome_reward]
    fin_cases t <;> fin_cases s <;> simp_all [strat, reward]
  · have hsum := salary.sum_posterior strat hs
    rw [value_salary hsum]
    rw [messageProb_strat] at hs
    fin_cases s
    · norm_num at hs
    · simp only [posterior_apply, messageProb_strat]
      norm_num [salary, strat, wage, reward, Fin.sum_univ_three]
    · simp only [posterior_apply, messageProb_strat]
      norm_num [salary, strat, wage, reward, Fin.sum_univ_three]

-- It satisfies (A0).
example : salary.SatisfiesA0 strat reward := by
  intro t ht
  rw [outcome_reward] at ht
  fin_cases t <;> simp_all [strat, reward]

-- It satisfies (P0): only message `0` is unused, and its reward is the value `30` of type `0`.
example : salary.SatisfiesP0 strat reward := by
  intro s hs
  rw [messageProb_strat] at hs
  fin_cases s
  · rw [EvidenceGame.typeValue, value_salary (by simp)]
    simp [wage, reward, Fin.sum_univ_three]
  · norm_num at hs
  · norm_num at hs

-- Its outcome gives `50` to types `0` and `1` and `90` to type `2`.
example : salary.outcome reward = ![50, 50, 90] := outcome_reward

-- After message `1`, the reward `50` maximizes the principal's payoff under the posterior.
example : ∀ x, salary.mixPayoff (salary.posterior strat 1) x ≤
    salary.mixPayoff (salary.posterior strat 1) 50 := by
  have hs : 0 < salary.messageProb strat 1 := by
    rw [messageProb_strat]
    norm_num
  refine (salary.eq_value_iff_forall_le (salary.isDist_posterior isStrategy_strat hs)).1 ?_
  rw [value_salary (salary.sum_posterior strat hs)]
  simp only [posterior_apply, messageProb_strat]
  norm_num [salary, strat, wage, Fin.sum_univ_three]

-- The incentive constraints hold for `(50, 50, 90)`, which is therefore an outcome.
example : ∃ ρ, salary.outcome ρ = ![50, 50, 90] := by
  refine (salary.exists_outcome_eq_iff _).2 fun t s hs => ?_
  fin_cases t <;> fin_cases s <;> first | (norm_num; done) | simp [salary, claims] at hs

-- The vector `(40, 50, 90)` is no outcome: type `0` would claim type `1`.
example : ¬ ∃ ρ, salary.outcome ρ = ![40, 50, 90] := by
  intro h
  have h' := (salary.exists_outcome_eq_iff _).1 h 0 1 (by decide)
  norm_num at h'

end DomainsTest.Economics.MechanismDesign.EvidenceGames
