/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.SAIRActivationMigration
import MathlibExt.Analysis.Convex.StdSimplexWeights

/-!
# Tests for the stationary equilibria of the SAIR activation–migration game

* The source's Proposition 1 fails as written: with two zones, one activation degree, a lockdown
  cost `2` for symptomatic agents in zone `0`, `δ^I_A = δ^R_I = δ^R_U = 1`, `c_mig = 1` and
  `α = 1/2` (`ceParams`), the disease-free social state `(cePolicy, ceDist)` meets the four
  conditions of the proposition in all five infection states, but it is no stationary
  equilibrium: in zone `0`, staying earns a symptomatic agent `-2` and leaving for zone `1`
  earns it `-3`, and an asymptomatic agent earns `-3/2` staying and `-1` leaving.
* With policies shared by `S`, `A` and `U` (`SharesUnawarePolicy`), a stationary equilibrium
  need not exist: with two zones, one activation degree, a lockdown cost `10` for symptomatic
  agents in zone `0`, `δ^I_A = δ^R_I = δ^R_U = 1`, `c_mig = 1` and `α = 1/4` (`shParams`),
  whatever the social state, in zone `0` moving earns an asymptomatic agent strictly more than
  staying and staying earns an unknowingly recovered agent strictly more than moving.
* The proposition fails in `U` too: with the parameters `wParams` below and every agent
  following the rule (`rulePolicy`, which satisfies `SharesUnawarePolicy`), unknowingly recovered
  agents in zone `1` earn `17/2` by leaving for zone `0`, as the rule prescribes, and `9` by
  staying.
* A disease-free stationary equilibrium `(wPolicy, wDist)` with two zones and two activation
  degrees (`wParams`), with susceptible agents in zone `0` and recovered agents in both zones;
  susceptible agents would leave zone `1` (`Z⁰_S = {1}`), while the agents in `A` and `U` stay
  there. `stationary_equilibria` applies to it.
* The infection formula at a distribution of asymptomatic agents: `P[S | S, 0, 1] = 81/101`.
-/

open Finset Convexity Cslib.Algorithms.Lean.MarkovDecision.Simplex

namespace DomainsTest.Biology.Epidemiology.SAIRActivationMigration

open Domains.Biology.Epidemiology.SAIRActivationMigration

/-! ## The source's Proposition 1 fails in `I` and `A` -/

-- Two zones, activation degree `0` only, `c[I, 0, 0] = 2` and every other cost `0`,
-- `δ^I_A = δ^R_I = δ^R_U = 1`, `δ^U_A = 0`, `c_mig = 1`, `c_dis = 0` and `α = 1/2`.
private noncomputable def ceParams : Parameters (Fin 2) 0 where
  βA := 0
  βI := 0
  δIA := 1
  δUA := 0
  δRI := 1
  δRU := 1
  ε := 1
  o _ := 0
  c s z _ := if s = .I ∧ z = 0 then 2 else 0
  cMig := 1
  cDis := 0
  α := 1 / 2
  βA_nonneg := le_rfl
  βA_le_one := zero_le_one
  βI_nonneg := le_rfl
  βI_le_one := zero_le_one
  δIA_nonneg := zero_le_one
  δUA_nonneg := le_rfl
  δIA_add_δUA_le_one := by norm_num
  δRI_nonneg := zero_le_one
  δRI_le_one := le_rfl
  δRU_nonneg := zero_le_one
  δRU_le_one := le_rfl
  ε_pos := one_pos
  α_nonneg := by norm_num
  α_lt_one := by norm_num

-- The fields of `ceParams` that the computations use.
private theorem ce_fields : ceParams.δIA = 1 ∧ ceParams.δUA = 0 ∧ ceParams.δRI = 1 ∧
    ceParams.δRU = 1 ∧ ceParams.cMig = 1 ∧ ceParams.cDis = 0 ∧ ceParams.α = 1 / 2 ∧
    (∀ a, ceParams.o a = 0) ∧
    ∀ s z a, ceParams.c s z a = if s = .I ∧ z = 0 then 2 else 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ _ _ => rfl⟩

-- Symptomatic agents in zone `0` move to zone `1`; every other agent stays.
private noncomputable def cePolicy : Policy (Fin 2) 0 := fun x =>
  StdSimplex.single (0, if x.1 = .I ∧ x.2 = 0 then 1 else x.2)

-- All agents susceptible, in zone `0`.
private noncomputable def ceDist : StdSimplex ℝ (State (Fin 2)) := StdSimplex.single (.S, 0)

-- The activation rewards: `-2` for `I` in zone `0`, `0` otherwise.
private theorem ce_activationReward (s : Infection) (z : Fin 2) (a : Fin 1) :
    activationReward ceParams s z a = if s = .I ∧ z = 0 then -2 else 0 := by
  simp only [activationReward, ce_fields]
  split_ifs <;> norm_num

-- The best activation rewards equal the activation rewards (one activation degree).
private theorem ce_maxActivationReward (s : Infection) (z : Fin 2) :
    maxActivationReward ceParams s z = if s = .I ∧ z = 0 then -2 else 0 := by
  simp [maxActivationReward, ce_activationReward]

-- The best activation reward over the zones is `0` in every infection state.
private theorem ce_bestActivationReward (s : Infection) :
    bestActivationReward ceParams s = 0 := by
  refine le_antisymm (sup'_le _ _ fun z _ => ?_) (le_sup'_of_le _ (mem_univ 1) ?_)
  · rw [ce_maxActivationReward]
    split_ifs <;> norm_num
  · simp [ce_maxActivationReward]

-- `Z⁰_I = {0}`, and `Z⁰_s` is empty for the other infection states.
private theorem ce_leaveZones (s : Infection) (z : Fin 2) :
    z ∈ leaveZones ceParams s ↔ s = .I ∧ z = 0 := by
  rw [leaveZones, mem_filter]
  simp only [mem_univ, true_and, ce_bestActivationReward, ce_maxActivationReward, ce_fields]
  split_ifs with h <;> simp only [h] <;> norm_num

-- `Z̄_I = {1}`, and `Z̄_s` holds both zones for the other infection states.
private theorem ce_bestZones (s : Infection) (z : Fin 2) :
    z ∈ bestZones ceParams s ↔ ¬ (s = .I ∧ z = 0) := by
  rw [bestZones, mem_filter]
  simp only [mem_univ, true_and, ce_bestActivationReward, ce_maxActivationReward]
  split_ifs with h <;> simp only [h] <;> norm_num

-- The only activation degree is a best one.
private theorem ce_optimalActivations (s : Infection) (z : Fin 2) (a : Fin 1) :
    a ∈ optimalActivations ceParams s z := by
  rw [optimalActivations, mem_filter]
  exact ⟨mem_univ a, by rw [ce_activationReward, ce_maxActivationReward]⟩

-- `cePolicy x` is the point mass at its action.
private theorem ce_weights (x : State (Fin 2)) (y : Action (Fin 2) 0) :
    (cePolicy x).weights y =
      if y = (0, if x.1 = .I ∧ x.2 = 0 then 1 else x.2) then 1 else 0 := by
  rw [cePolicy, StdSimplex.weights_single, Finsupp.single_apply]
  exact if_congr eq_comm rfl rfl

-- The social state satisfies the rule of the proposition in all five infection states.
private theorem ce_followsRule (s : Infection) : FollowsRule ceParams cePolicy s := by
  intro z y hy
  rw [ce_weights] at hy
  have hy' : y = (0, if s = .I ∧ z = 0 then 1 else z) := by
    by_contra h
    exact hy (ite_eq_right h)
  subst hy'
  refine ⟨ce_optimalActivations _ _ _, fun hz => ?_, fun hz => ?_⟩
  · rw [ce_leaveZones] at hz
    obtain ⟨rfl, rfl⟩ := hz
    simp [ce_bestZones]
  · rw [ce_leaveZones] at hz
    simp [hz]

-- `ceDist` is the point mass at `(S, 0)`.
private theorem ce_dist (x : State (Fin 2)) :
    ceDist.weights x = if x = (.S, 0) then 1 else 0 := by
  rw [ceDist, StdSimplex.weights_single, Finsupp.single_apply]
  exact if_congr eq_comm rfl rfl

-- `ceDist` puts no mass on `A` and `I`.
private theorem ce_diseaseFree (z : Fin 2) :
    ceDist.weights (.A, z) = 0 ∧ ceDist.weights (.I, z) = 0 := by
  simp [ce_dist]

-- Recovered agents, who stay and earn `0`, have value `0`.
private theorem ce_value_recovered (z : Fin 2) : value ceParams cePolicy ceDist (.R, z) = 0 := by
  rw [value_self ceParams (by norm_num [ce_fields]) (by norm_num [ce_fields]) ce_diseaseFree
    (Or.inr rfl) (ce_followsRule .R) z, ruleValue, ite_eq_right (by simp [ce_leaveZones]),
    ce_maxActivationReward]
  simp

-- The deviation reward of a symptomatic agent: today's reward, plus `α` times the value of a
-- recovered agent at the destination (`δ^R_I = 1`).
private theorem ce_deviationReward_I (z : Fin 2) (y : Action (Fin 2) 0) :
    deviationReward ceParams cePolicy ceDist (.I, z) y =
      -(if z = 0 then 2 else 0) - (if y.2 = z then 0 else 1) := by
  rw [deviationReward_eq, sum_infection]
  simp only [infectionProb, ce_value_recovered, mdp, ce_fields]
  split_ifs <;> simp_all

-- Symptomatic agents have value `-3` in zone `0`, where they pay `2` and the migration cost, and
-- `0` in zone `1`.
private theorem ce_value_I (z : Fin 2) :
    value ceParams cePolicy ceDist (.I, z) = if z = 0 then -3 else 0 := by
  rw [value_eq, Fintype.sum_prod_type]
  simp only [StochasticPolicy.prob, ce_weights, ce_deviationReward_I]
  fin_cases z <;> norm_num [Fin.sum_univ_two]

-- The deviation reward of an asymptomatic agent: today's reward, plus `α` times the value of a
-- symptomatic agent at the destination (`δ^I_A = 1`, `δ^U_A = 0`).
private theorem ce_deviationReward_A (z : Fin 2) (y : Action (Fin 2) 0) :
    deviationReward ceParams cePolicy ceDist (.A, z) y =
      -(if y.2 = z then 0 else 1) + 1 / 2 * (if y.2 = 0 then -3 else 0) := by
  rw [deviationReward_eq, sum_infection]
  simp only [infectionProb, ce_value_I, mdp, ce_fields]
  split_ifs <;> simp_all

/-- Proposition 1 of the source fails as written. The parameters `ceParams` satisfy all its
assumptions (`δ^R_U = 1 > 0`, `α = 1/2`, `c_mig = 1`, with `δ^I_A, δ^R_I > 0`, `o = 0` and
`c ≥ 0` ordered and non-decreasing in `a`), the social state `(cePolicy, ceDist)` has no mass on
`A`, `I`, `U`, nor on `(s, z)` with `z ∈ Z⁰_s`, and its policy follows the rule in every infection
state, so it meets the five conditions of the proposition;
but symptomatic agents in zone `0`, who leave `Z⁰_I = {0}` for `Z̄_I = {1}`, do better staying,
and asymptomatic agents in zone `0`, who stay, do better moving. -/
example : (0 < ceParams.δIA ∧ 0 < ceParams.δRI ∧ 0 < ceParams.δRU ∧ 0 < ceParams.α ∧
      ceParams.α < 1 ∧ 0 < ceParams.cMig) ∧
    (Monotone ceParams.o ∧ ceParams.o 0 = 0 ∧ ∀ a, 0 ≤ ceParams.o a) ∧
    (∀ s z, Monotone (ceParams.c s z)) ∧ (∀ s z a, 0 ≤ ceParams.c s z a) ∧
    (∀ z a, ceParams.c .S z a ≤ ceParams.c .I z a ∧ ceParams.c .A z a = ceParams.c .S z a ∧
      ceParams.c .U z a = ceParams.c .S z a ∧ ceParams.c .R z a ≤ ceParams.c .S z a) ∧
    (∀ z, ceDist.weights (.A, z) = 0 ∧ ceDist.weights (.I, z) = 0 ∧
      ceDist.weights (.U, z) = 0) ∧
    (∀ s z, z ∈ leaveZones ceParams s → ceDist.weights (s, z) = 0) ∧
    (∀ s, FollowsRule ceParams cePolicy s) ∧
    cePolicy (.I, 0) ∉ bestResponse ceParams cePolicy ceDist (.I, 0) ∧
    cePolicy (.A, 0) ∉ bestResponse ceParams cePolicy ceDist (.A, 0) ∧
    ¬ IsStationaryEquilibrium ceParams cePolicy ceDist := by
  have hI : cePolicy (.I, 0) ∉ bestResponse ceParams cePolicy ceDist (.I, 0) := by
    rw [mem_bestResponse_iff]
    intro h
    have := h (0, 1) (by simp [ce_weights]) (0, 0)
    simp only [ce_deviationReward_I] at this
    norm_num at this
  have hA : cePolicy (.A, 0) ∉ bestResponse ceParams cePolicy ceDist (.A, 0) := by
    rw [mem_bestResponse_iff]
    intro h
    have := h (0, 0) (by simp [ce_weights]) (0, 1)
    simp only [ce_deviationReward_A] at this
    norm_num at this
  refine ⟨by norm_num [ce_fields], ⟨fun _ _ _ => le_rfl, rfl, fun _ => le_rfl⟩,
    fun s z a b _ => le_rfl, fun s z a => ?_, fun z a => ?_, fun z => by simp [ce_dist],
    fun s z hz => ?_, ce_followsRule, hI, hA, fun h => hI (h.1 _)⟩
  · rw [ce_fields.2.2.2.2.2.2.2.2]
    split_ifs <;> norm_num
  · simp only [ce_fields.2.2.2.2.2.2.2.2]
    split_ifs <;> simp_all
  · rw [ce_leaveZones] at hz
    obtain ⟨rfl, rfl⟩ := hz
    simp [ce_dist]

/-! ## With policies shared by `S`, `A` and `U`, stationary equilibria need not exist -/

-- Two zones, activation degree `0` only, `c[I, 0, 0] = 10` and every other cost `0`,
-- `δ^I_A = δ^R_I = δ^R_U = 1`, `δ^U_A = 0`, `c_mig = 1`, `c_dis = 0` and `α = 1/4`.
private noncomputable def shParams : Parameters (Fin 2) 0 where
  βA := 0
  βI := 0
  δIA := 1
  δUA := 0
  δRI := 1
  δRU := 1
  ε := 1
  o _ := 0
  c s z _ := if s = .I ∧ z = 0 then 10 else 0
  cMig := 1
  cDis := 0
  α := 1 / 4
  βA_nonneg := le_rfl
  βA_le_one := zero_le_one
  βI_nonneg := le_rfl
  βI_le_one := zero_le_one
  δIA_nonneg := zero_le_one
  δUA_nonneg := le_rfl
  δIA_add_δUA_le_one := by norm_num
  δRI_nonneg := zero_le_one
  δRI_le_one := le_rfl
  δRU_nonneg := zero_le_one
  δRU_le_one := le_rfl
  ε_pos := one_pos
  α_nonneg := by norm_num
  α_lt_one := by norm_num

-- The fields of `shParams` that the computations use.
private theorem sh_fields : shParams.δIA = 1 ∧ shParams.δUA = 0 ∧ shParams.δRI = 1 ∧
    shParams.δRU = 1 ∧ shParams.cMig = 1 ∧ shParams.cDis = 0 ∧ shParams.α = 1 / 4 ∧
    (∀ a, shParams.o a = 0) ∧
    ∀ s z a, shParams.c s z a = if s = .I ∧ z = 0 then 10 else 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ _ _ => rfl⟩

section Shared

variable (π : Policy (Fin 2) 0) (d : StdSimplex ℝ (State (Fin 2)))

-- Recovered agents pay at most the migration cost, so their values lie in `[-4/3, 0]`.
private theorem sh_value_R (z : Fin 2) :
    -(4 / 3) ≤ value shParams π d (.R, z) ∧ value shParams π d (.R, z) ≤ 0 := by
  have h := value_recovered_mem_Icc shParams π d (lo := -1) (hi := 0)
    (fun z y => by simp only [mdp, sh_fields]; split_ifs <;> simp_all)
    (fun z y => by simp only [mdp, sh_fields]; split_ifs <;> simp_all) z
  rw [sh_fields.2.2.2.2.2.2.1] at h
  norm_num at h
  exact ⟨by linarith [h.1], h.2⟩

-- The deviation reward of a symptomatic agent: today's reward, plus `α` times the value of a
-- recovered agent at the destination (`δ^R_I = 1`).
private theorem sh_deviationReward_I (z : Fin 2) (y : Action (Fin 2) 0) :
    deviationReward shParams π d (.I, z) y = -(if z = 0 then 10 else 0) -
      (if y.2 = z then 0 else 1) + 1 / 4 * value shParams π d (.R, y.2) := by
  rw [deviationReward_eq, sum_infection]
  simp only [infectionProb, mdp, sh_fields]
  split_ifs <;> simp_all

-- Symptomatic agents in zone `0` have value at most `-10`, in zone `1` at least `-4/3`.
private theorem sh_value_I :
    value shParams π d (.I, 0) ≤ -10 ∧ -(4 / 3) ≤ value shParams π d (.I, 1) := by
  constructor
  · rw [value_eq]
    calc ∑ y, π.prob (.I, 0) y * deviationReward shParams π d (.I, 0) y
        ≤ ∑ y, π.prob (.I, 0) y * (-10) := by
          refine sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (π.prob_nonneg _ _)
          rw [sh_deviationReward_I]
          have := (sh_value_R π d y.2).2
          split_ifs <;> simp_all <;> linarith
      _ = -10 := by rw [← sum_mul, π.sum_prob, one_mul]
  · rw [value_eq]
    calc -(4 / 3) = ∑ y, π.prob (.I, 1) y * (-(4 / 3)) := by rw [← sum_mul, π.sum_prob, one_mul]
      _ ≤ ∑ y, π.prob (.I, 1) y * deviationReward shParams π d (.I, 1) y := by
          refine sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (π.prob_nonneg _ _)
          rw [sh_deviationReward_I]
          have := (sh_value_R π d y.2).1
          split_ifs <;> simp_all <;> linarith

-- The deviation reward of an asymptomatic agent: today's reward, plus `α` times the value of a
-- symptomatic agent at the destination (`δ^I_A = 1`, `δ^U_A = 0`).
private theorem sh_deviationReward_A (y : Action (Fin 2) 0) :
    deviationReward shParams π d (.A, 0) y =
      -(if y.2 = 0 then 0 else 1) + 1 / 4 * value shParams π d (.I, y.2) := by
  rw [deviationReward_eq, sum_infection]
  simp only [infectionProb, mdp, sh_fields]
  split_ifs <;> simp_all

-- The deviation reward of an unknowingly recovered agent: today's reward, plus `α` times the
-- value of a recovered agent at the destination (`δ^R_U = 1`).
private theorem sh_deviationReward_U (y : Action (Fin 2) 0) :
    deviationReward shParams π d (.U, 0) y =
      -(if y.2 = 0 then 0 else 1) + 1 / 4 * value shParams π d (.R, y.2) := by
  rw [deviationReward_eq, sum_infection]
  simp only [infectionProb, mdp, sh_fields]
  split_ifs <;> simp_all

end Shared

/-- With policies shared by `S`, `A` and `U` (`SharesUnawarePolicy`), the existence of
stationary equilibria fails. The parameters `shParams` satisfy all the source's assumptions
(`δ^I_A, δ^R_I > 0`, `o = 0` and `c ≥ 0` ordered and non-decreasing in `a`, `c_mig = 1 ≥ 0`,
`α = 1/4`), yet no social state with a shared policy is a stationary equilibrium: in zone `0`,
asymptomatic agents, who become symptomatic, strictly prefer to move to zone `1`, while
unknowingly recovered agents, who become recovered, strictly prefer to stay. -/
example : (0 < shParams.δIA ∧ 0 < shParams.δRI ∧ 0 < shParams.α ∧ shParams.α < 1 ∧
      0 < shParams.cMig) ∧
    (Monotone shParams.o ∧ shParams.o 0 = 0 ∧ ∀ a, 0 ≤ shParams.o a) ∧
    (∀ s z, Monotone (shParams.c s z)) ∧ (∀ s z a, 0 ≤ shParams.c s z a) ∧
    (∀ z a, shParams.c .S z a ≤ shParams.c .I z a ∧ shParams.c .A z a = shParams.c .S z a ∧
      shParams.c .U z a = shParams.c .S z a ∧ shParams.c .R z a ≤ shParams.c .S z a) ∧
    ∀ (π : Policy (Fin 2) 0) (d : StdSimplex ℝ (State (Fin 2))), SharesUnawarePolicy π →
      ¬ IsStationaryEquilibrium shParams π d := by
  refine ⟨by norm_num [sh_fields], ⟨fun _ _ _ => le_rfl, rfl, fun _ => le_rfl⟩,
    fun s z a b _ => le_rfl, fun s z a => ?_, fun z a => ?_, fun π d hsh hSE => ?_⟩
  · rw [sh_fields.2.2.2.2.2.2.2.2]
    split_ifs <;> norm_num
  · simp only [sh_fields.2.2.2.2.2.2.2.2]
    split_ifs <;> simp_all
  have hR0 := sh_value_R π d 0
  have hR1 := sh_value_R π d 1
  have hI := sh_value_I π d
  -- asymptomatic agents in zone `0` never stay
  have hA : (π (.A, 0)).weights (0, 0) = 0 := by
    by_contra h
    have := (mem_bestResponse_iff shParams π d _ _).1 (hSE.1 (.A, 0)) (0, 0) h (0, 1)
    simp only [sh_deviationReward_A] at this
    norm_num at this
    linarith
  -- unknowingly recovered agents in zone `0` never move
  have hU : (π (.U, 0)).weights (0, 1) = 0 := by
    by_contra h
    have := (mem_bestResponse_iff shParams π d _ _).1 (hSE.1 (.U, 0)) (0, 1) h (0, 0)
    simp only [sh_deviationReward_U] at this
    norm_num at this
    linarith
  have htot := (π (.A, 0)).total_of_fintype
  rw [Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_two, hA, (hsh 0).1,
    ← (hsh 0).2, hU] at htot
  norm_num at htot

/-! ## A disease-free stationary equilibrium with two zones and two activation degrees -/

-- Two zones and activation degrees `0, 1`, with `o[a] = a`; zone `0` has no lockdown and zone
-- `1` costs `3 a` to `S`, `A` and `U`; `I` pays `3 a` in both zones and `R` nothing;
-- `δ^I_A = δ^R_I = δ^R_U = 1`, `δ^U_A = 0`, `c_mig = 1/2`, `c_dis = 10` and `α = 9/10`.
private noncomputable def wParams : Parameters (Fin 2) 1 where
  βA := 1 / 5
  βI := 1 / 5
  δIA := 1
  δUA := 0
  δRI := 1
  δRU := 1
  ε := 1 / 100
  o a := ((a : ℕ) : ℝ)
  c s z a := if s = .I then 3 * ((a : ℕ) : ℝ) else if s = .R then 0 else
    if z = 1 then 3 * ((a : ℕ) : ℝ) else 0
  cMig := 1 / 2
  cDis := 10
  α := 9 / 10
  βA_nonneg := by norm_num
  βA_le_one := by norm_num
  βI_nonneg := by norm_num
  βI_le_one := by norm_num
  δIA_nonneg := zero_le_one
  δUA_nonneg := le_rfl
  δIA_add_δUA_le_one := by norm_num
  δRI_nonneg := zero_le_one
  δRI_le_one := le_rfl
  δRU_nonneg := zero_le_one
  δRU_le_one := le_rfl
  ε_pos := by norm_num
  α_nonneg := by norm_num
  α_lt_one := by norm_num

-- The fields of `wParams` that the computations use.
private theorem w_fields : wParams.δIA = 1 ∧ wParams.δUA = 0 ∧ wParams.δRI = 1 ∧
    wParams.δRU = 1 ∧ wParams.cMig = 1 / 2 ∧ wParams.cDis = 10 ∧ wParams.α = 9 / 10 ∧
    (∀ a, wParams.o a = ((a : ℕ) : ℝ)) ∧
    ∀ s z a, wParams.c s z a = if s = .I then 3 * ((a : ℕ) : ℝ) else if s = .R then 0 else
      if z = 1 then 3 * ((a : ℕ) : ℝ) else 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ _ _ => rfl⟩

-- A maximum over two indices is the larger of the two values.
private theorem sup'_fin_two (f : Fin 2 → ℝ) (h : (univ : Finset (Fin 2)).Nonempty) :
    univ.sup' h f = max (f 0) (f 1) :=
  le_antisymm (sup'_le _ _ fun i _ => by fin_cases i <;> simp)
    (max_le (le_sup' f (mem_univ 0)) (le_sup' f (mem_univ 1)))

-- The best activation rewards: `0` for `I`, `1` for `R`, and `1` in zone `0` and `0` in zone
-- `1` for `S`, `A`, `U`.
private theorem w_maxActivationReward (s : Infection) (z : Fin 2) :
    maxActivationReward wParams s z =
      if s = .I then 0 else if s = .R then 1 else if z = 1 then 0 else 1 := by
  rw [maxActivationReward, sup'_fin_two]
  simp only [activationReward, w_fields]
  fin_cases z <;> cases s <;> norm_num

-- The activation rewards `a - c[s, z, a]`.
private theorem w_activationReward (s : Infection) (z : Fin 2) (a : Fin 2) :
    activationReward wParams s z a = ((a : ℕ) : ℝ) - (if s = .I then 3 * ((a : ℕ) : ℝ) else
      if s = .R then 0 else if z = 1 then 3 * ((a : ℕ) : ℝ) else 0) := by
  simp only [activationReward, w_fields]

-- The best activation reward over the zones: `0` for `I`, `1` otherwise.
private theorem w_bestActivationReward (s : Infection) :
    bestActivationReward wParams s = if s = .I then 0 else 1 := by
  rw [bestActivationReward, sup'_fin_two, w_maxActivationReward, w_maxActivationReward]
  cases s <;> norm_num

-- `Z⁰_S = {1}` and `Z⁰_R = ∅`.
private theorem w_leaveZones : (1 : Fin 2) ∈ leaveZones wParams .S ∧
    (0 : Fin 2) ∉ leaveZones wParams .S ∧ ∀ z, z ∉ leaveZones wParams .R := by
  simp only [leaveZones, mem_filter, mem_univ, true_and, w_bestActivationReward,
    w_maxActivationReward, w_fields]
  refine ⟨by norm_num, by norm_num, fun z => by norm_num⟩

-- Zone `0` is a best zone of `S`.
private theorem w_bestZones : (0 : Fin 2) ∈ bestZones wParams .S := by
  simp only [bestZones, mem_filter, mem_univ, true_and, w_bestActivationReward,
    w_maxActivationReward]
  norm_num

-- The actions of the equilibrium policy: `S` activates in zone `0` and leaves zone `1`
-- inactive; `A` and `U` activate in zone `0` and stay inactive in zone `1`; `I` stays inactive
-- and `R` stays active.
private def wAction : State (Fin 2) → Action (Fin 2) 1
  | (.S, z) => if z = 1 then (0, 0) else (1, 0)
  | (.A, z) => if z = 1 then (0, 1) else (1, 0)
  | (.U, z) => if z = 1 then (0, 1) else (1, 0)
  | (.I, z) => (0, z)
  | (.R, z) => (1, z)

-- The equilibrium policy plays `wAction`.
private noncomputable def wPolicy : Policy (Fin 2) 1 := fun x => StdSimplex.single (wAction x)

-- `wPolicy x` is the point mass at `wAction x`.
private theorem w_weights (x : State (Fin 2)) (y : Action (Fin 2) 1) :
    (wPolicy x).weights y = if y = wAction x then 1 else 0 := by
  rw [wPolicy, StdSimplex.weights_single, Finsupp.single_apply]
  exact if_congr eq_comm rfl rfl

-- `wPolicy x` charges only `wAction x`.
private theorem w_eq_of_weights {x : State (Fin 2)} {y : Action (Fin 2) 1}
    (hy : (wPolicy x).weights y ≠ 0) : y = wAction x := by
  by_contra h
  exact hy (by rw [w_weights, ite_eq_right h])

-- The weights of the distribution: `3/4` on `(S, 0)` and `1/8` on each `(R, z)`.
private noncomputable def wWeights (x : State (Fin 2)) : ℝ :=
  if x = (.S, 0) then 3 / 4 else if x.1 = .R then 1 / 8 else 0

-- The equilibrium distribution, with weights `wWeights`.
private noncomputable def wDist : StdSimplex ℝ (State (Fin 2)) :=
  StdSimplex.ofWeights wWeights (fun x => by unfold wWeights; split_ifs <;> norm_num) (by
    simp only [wWeights, Fintype.sum_prod_type, sum_infection, Fin.sum_univ_two]
    norm_num)

-- The weights of `wDist` are `wWeights`.
private theorem w_dist (x : State (Fin 2)) : wDist.weights x = wWeights x :=
  StdSimplex.ofWeights_weights _ _ _ _

-- `wDist` puts no mass on `A`, `I` and `U`.
private theorem w_diseaseFree (z : Fin 2) :
    wDist.weights (.A, z) = 0 ∧ wDist.weights (.I, z) = 0 ∧ wDist.weights (.U, z) = 0 := by
  simp [w_dist, wWeights]

-- In particular no mass on `A` and `I`.
private theorem w_diseaseFree' (z : Fin 2) :
    wDist.weights (.A, z) = 0 ∧ wDist.weights (.I, z) = 0 :=
  ⟨(w_diseaseFree z).1, (w_diseaseFree z).2.1⟩

-- Susceptible agents follow the rule: they activate in zone `0` and leave zone `1` for zone `0`.
private theorem w_followsRule_S : FollowsRule wParams wPolicy .S := by
  intro z y hy
  obtain rfl := w_eq_of_weights hy
  fin_cases z
  · refine ⟨?_, fun h => absurd h w_leaveZones.2.1, fun _ => rfl⟩
    simp [optimalActivations, w_activationReward, w_maxActivationReward, wAction]
  · refine ⟨?_, fun _ => w_bestZones, fun h => absurd w_leaveZones.1 h⟩
    simp [optimalActivations, w_activationReward, w_maxActivationReward, wAction]

-- Recovered agents follow the rule: they activate and stay.
private theorem w_followsRule_R : FollowsRule wParams wPolicy .R := by
  intro z y hy
  obtain rfl := w_eq_of_weights hy
  refine ⟨?_, fun h => absurd h (w_leaveZones.2.2 z), fun _ => rfl⟩
  simp [optimalActivations, w_activationReward, w_maxActivationReward, wAction]

-- Recovered agents have value `1 / (1 - 9/10) = 10`.
private theorem w_value_R (z : Fin 2) : value wParams wPolicy wDist (.R, z) = 10 := by
  rw [value_self wParams (by norm_num [w_fields]) (by norm_num [w_fields]) w_diseaseFree'
    (Or.inr rfl) w_followsRule_R z, ruleValue, ite_eq_right (w_leaveZones.2.2 z),
    w_maxActivationReward, w_fields.2.2.2.2.2.2.1]
  norm_num

-- The deviation reward of a symptomatic agent: today's reward, plus `α` times the value `10`
-- of a recovered agent (`δ^R_I = 1`).
private theorem w_deviationReward_I (z : Fin 2) (y : Action (Fin 2) 1) :
    deviationReward wParams wPolicy wDist (.I, z) y =
      -2 * ((y.1 : ℕ) : ℝ) - (if y.2 = z then 0 else 1 / 2) - 1 := by
  rw [deviationReward_eq, sum_infection]
  simp only [infectionProb, w_value_R, mdp, w_fields]
  split_ifs <;> simp_all <;> ring

-- Symptomatic agents have value `0 - 10 + (9/10) 10 = -1`.
private theorem w_value_I (z : Fin 2) : value wParams wPolicy wDist (.I, z) = -1 := by
  rw [value_eq, Fintype.sum_prod_type]
  simp only [StochasticPolicy.prob, w_weights, w_deviationReward_I, wAction]
  fin_cases z <;> norm_num [Fin.sum_univ_two]

-- The deviation rewards of the agents without symptoms, in `A` and `U`: today's reward, plus
-- `α` times the value of the symptomatic agent (`δ^I_A = 1`, `δ^U_A = 0`), respectively of the
-- recovered agent (`δ^R_U = 1`), that the agent becomes.
private theorem w_deviationReward_AU (s : Infection) (hs : s = .A ∨ s = .U) (z : Fin 2)
    (y : Action (Fin 2) 1) :
    deviationReward wParams wPolicy wDist (s, z) y = ((y.1 : ℕ) : ℝ) -
      (if z = 1 then 3 * ((y.1 : ℕ) : ℝ) else 0) - (if y.2 = z then 0 else 1 / 2) +
        (if s = .A then -(9 / 10) else 9) := by
  rw [deviationReward_eq, sum_infection]
  rcases hs with rfl | rfl <;> simp only [infectionProb, w_value_R, w_value_I, mdp, w_fields] <;>
    split_ifs <;> simp_all

-- Best responses in `I`, `A` and `U`: the actions of `wAction` maximize the deviation reward.
private theorem w_mem_bestResponse (s : Infection) (hs : s = .I ∨ s = .A ∨ s = .U) (z : Fin 2) :
    wPolicy (s, z) ∈ bestResponse wParams wPolicy wDist (s, z) := by
  rw [mem_bestResponse_iff]
  intro y hy y'
  obtain rfl := w_eq_of_weights hy
  obtain ⟨a', z'⟩ := y'
  rcases hs with rfl | rfl | rfl
  · simp only [w_deviationReward_I, wAction]
    fin_cases a' <;> fin_cases z' <;> fin_cases z <;> norm_num
  · simp only [w_deviationReward_AU .A (Or.inl rfl), wAction]
    fin_cases a' <;> fin_cases z' <;> fin_cases z <;> norm_num
  · simp only [w_deviationReward_AU .U (Or.inr rfl), wAction]
    fin_cases a' <;> fin_cases z' <;> fin_cases z <;> norm_num

/-- A disease-free stationary equilibrium with two zones and two activation degrees. With the
parameters `wParams`, `Z⁰_S = {1}` and `0 ∈ Z̄_S`. In the social state `(wPolicy, wDist)`, a
quarter of the agents is recovered, half of them in each zone, and the rest is susceptible and
in zone `0`; susceptible agents activate in zone `0` and leave zone `1` inactive, recovered
agents activate and stay, symptomatic agents stay inactive, and the agents in `A` and `U`
activate in zone `0` and stay inactive in zone `1`. It is a stationary equilibrium, and its
policy does not satisfy `SharesUnawarePolicy`. -/
example : (1 : Fin 2) ∈ leaveZones wParams .S ∧ (0 : Fin 2) ∉ leaveZones wParams .S ∧
    (0 : Fin 2) ∈ bestZones wParams .S ∧
    IsStationaryEquilibrium wParams wPolicy wDist ∧ ¬ SharesUnawarePolicy wPolicy := by
  refine ⟨w_leaveZones.1, w_leaveZones.2.1, w_bestZones, ⟨fun x => ?_, ?_⟩, fun h => ?_⟩
  · obtain ⟨s, z⟩ := x
    cases s
    · exact mem_bestResponse_self wParams (by norm_num [w_fields]) (by norm_num [w_fields])
        w_diseaseFree' (Or.inl rfl) w_followsRule_S z
    · exact w_mem_bestResponse .A (by simp) z
    · exact w_mem_bestResponse .I (by simp) z
    · exact mem_bestResponse_self wParams (by norm_num [w_fields]) (by norm_num [w_fields])
        w_diseaseFree' (Or.inr rfl) w_followsRule_R z
    · exact w_mem_bestResponse .U (by simp) z
  · refine stationary_of_stay wParams w_diseaseFree fun s hs z hz y hy => ?_
    obtain rfl := w_eq_of_weights hy
    rw [w_dist] at hz
    rcases hs with rfl | rfl
    · fin_cases z
      · rfl
      · simp [wWeights] at hz
    · rfl
  · have := congrArg (fun σ : StdSimplex ℝ (Action (Fin 2) 1) => σ.weights (0, 1)) (h 1).1
    simp only [w_weights, wAction] at this
    norm_num at this

-- `wDist` puts no mass on `(s, z)` with `z ∈ Z⁰_s`.
private theorem w_dist_leaveZones (s : Infection) (z : Fin 2) (hz : z ∈ leaveZones wParams s) :
    wDist.weights (s, z) = 0 := by
  rw [w_dist, wWeights]
  cases s
  · fin_cases z
    · exact absurd hz w_leaveZones.2.1
    · simp
  · simp
  · simp
  · exact absurd hz (w_leaveZones.2.2 z)
  · simp

/-- `stationary_equilibria` at `(wPolicy, wDist)`: the distribution is stationary, and some policy
that agrees with `wPolicy` in `S` and `R` gives a stationary equilibrium; item 1 gives a
stationary equilibrium of `wParams`. -/
example : (∃ (π : Policy (Fin 2) 1) (d : StdSimplex ℝ (State (Fin 2))),
      IsStationaryEquilibrium wParams π d) ∧
    (∀ x', wDist.weights x' = ∑ x, wDist.weights x * policyKernel (mdp wParams wPolicy wDist)
      wPolicy x x') ∧
    ∃ π' : Policy (Fin 2) 1, (∀ z, π' (.S, z) = wPolicy (.S, z) ∧
      π' (.R, z) = wPolicy (.R, z)) ∧ IsStationaryEquilibrium wParams π' wDist := by
  have h := (stationary_equilibria wParams).2 (by norm_num [w_fields]) (by norm_num [w_fields])
    wPolicy wDist w_diseaseFree w_dist_leaveZones w_followsRule_S w_followsRule_R
  exact ⟨(stationary_equilibria wParams).1, h.1, h.2.2.2⟩

/-! ## The source's Proposition 1 fails in `U` -/

-- For `s ∈ {A, U}`, whose costs are those of `S`: `Z⁰_s = {1}`, and zone `0` is a best zone.
private theorem w_leaveZones_AU {s : Infection} (hs : s = .A ∨ s = .U) :
    (1 : Fin 2) ∈ leaveZones wParams s ∧ (0 : Fin 2) ∉ leaveZones wParams s ∧
      (0 : Fin 2) ∈ bestZones wParams s := by
  rcases hs with rfl | rfl <;>
    simp only [leaveZones, bestZones, mem_filter, mem_univ, true_and, w_bestActivationReward,
      w_maxActivationReward, w_fields] <;> norm_num

-- `Z⁰_I = ∅`.
private theorem w_leaveZones_I (z : Fin 2) : z ∉ leaveZones wParams .I := by
  simp only [leaveZones, mem_filter, mem_univ, true_and, w_bestActivationReward,
    w_maxActivationReward, w_fields]
  norm_num

-- The actions of the rule with the parameters `wParams`: those of `wAction`, except that the
-- agents in `A` and `U` leave zone `1` for zone `0`, inactive.
private def ruleAction : State (Fin 2) → Action (Fin 2) 1
  | (.A, z) => if z = 1 then (0, 0) else (1, 0)
  | (.U, z) => if z = 1 then (0, 0) else (1, 0)
  | x => wAction x

-- The policy that plays `ruleAction`.
private noncomputable def rulePolicy : Policy (Fin 2) 1 := fun x =>
  StdSimplex.single (ruleAction x)

-- `rulePolicy x` charges only `ruleAction x`.
private theorem rule_eq_of_weights {x : State (Fin 2)} {y : Action (Fin 2) 1}
    (hy : (rulePolicy x).weights y ≠ 0) : y = ruleAction x := by
  by_contra h
  refine hy ?_
  rw [rulePolicy, StdSimplex.weights_single, Finsupp.single_apply]
  exact ite_eq_right (Ne.symm h)

-- Every agent follows the rule under `rulePolicy`.
private theorem rule_followsRule (s : Infection) : FollowsRule wParams rulePolicy s := by
  intro z y hy
  obtain rfl := rule_eq_of_weights hy
  cases s <;> fin_cases z
  · refine ⟨?_, fun h => absurd h w_leaveZones.2.1, fun _ => rfl⟩
    simp [optimalActivations, w_activationReward, w_maxActivationReward, ruleAction, wAction]
  · refine ⟨?_, fun _ => w_bestZones, fun h => absurd w_leaveZones.1 h⟩
    simp [optimalActivations, w_activationReward, w_maxActivationReward, ruleAction, wAction]
  · refine ⟨?_, fun h => absurd h (w_leaveZones_AU (Or.inl rfl)).2.1, fun _ => rfl⟩
    simp [optimalActivations, w_activationReward, w_maxActivationReward, ruleAction]
  · refine ⟨?_, fun _ => (w_leaveZones_AU (Or.inl rfl)).2.2,
      fun h => absurd (w_leaveZones_AU (Or.inl rfl)).1 h⟩
    simp [optimalActivations, w_activationReward, w_maxActivationReward, ruleAction]
  · refine ⟨?_, fun h => absurd h (w_leaveZones_I 0), fun _ => rfl⟩
    simp [optimalActivations, w_activationReward, w_maxActivationReward, ruleAction, wAction]
  · refine ⟨?_, fun h => absurd h (w_leaveZones_I 1), fun _ => rfl⟩
    simp [optimalActivations, w_activationReward, w_maxActivationReward, ruleAction, wAction]
  · refine ⟨?_, fun h => absurd h (w_leaveZones.2.2 0), fun _ => rfl⟩
    simp [optimalActivations, w_activationReward, w_maxActivationReward, ruleAction, wAction]
  · refine ⟨?_, fun h => absurd h (w_leaveZones.2.2 1), fun _ => rfl⟩
    simp [optimalActivations, w_activationReward, w_maxActivationReward, ruleAction, wAction]
  · refine ⟨?_, fun h => absurd h (w_leaveZones_AU (Or.inr rfl)).2.1, fun _ => rfl⟩
    simp [optimalActivations, w_activationReward, w_maxActivationReward, ruleAction]
  · refine ⟨?_, fun _ => (w_leaveZones_AU (Or.inr rfl)).2.2,
      fun h => absurd (w_leaveZones_AU (Or.inr rfl)).1 h⟩
    simp [optimalActivations, w_activationReward, w_maxActivationReward, ruleAction]

-- Under `rulePolicy`, recovered agents have value `1 / (1 - 9/10) = 10`.
private theorem rule_value_R (z : Fin 2) : value wParams rulePolicy wDist (.R, z) = 10 := by
  rw [value_self wParams (by norm_num [w_fields]) (by norm_num [w_fields]) w_diseaseFree'
    (Or.inr rfl) (rule_followsRule .R) z, ruleValue, ite_eq_right (w_leaveZones.2.2 z),
    w_maxActivationReward, w_fields.2.2.2.2.2.2.1]
  norm_num

-- When recovered agents have value `10` in both zones, an unknowingly recovered agent in zone
-- `1` (`δ^R_U = 1`) earns `a - 3 a`, minus `c_mig = 1/2` if it moves, plus `(9/10) 10 = 9`.
private theorem w_deviationReward_U1 (π : Policy (Fin 2) 1)
    (hR : ∀ z, value wParams π wDist (.R, z) = 10) (y : Action (Fin 2) 1) :
    deviationReward wParams π wDist (.U, 1) y =
      ((y.1 : ℕ) : ℝ) - 3 * ((y.1 : ℕ) : ℝ) - (if y.2 = 1 then 0 else 1 / 2) + 9 := by
  rw [deviationReward_eq, sum_infection]
  simp only [infectionProb, hR, mdp, w_fields]
  split_ifs <;> simp_all

/-- Proposition 1 of the source fails in `U` as well. The parameters `wParams` satisfy all its
assumptions (`δ^I_A, δ^R_I, δ^R_U > 0`, `α = 9/10`, `c_mig = 1/2`, `o ≥ 0` non-decreasing with
`o[0] = 0`, and `c ≥ 0` ordered and non-decreasing in `a`). With every agent following the rule
(`rulePolicy`, which satisfies `SharesUnawarePolicy`), the social state `(rulePolicy, wDist)`
meets the five conditions of the proposition in all five infection states; but unknowingly
recovered agents in zone `1`, who leave `Z⁰_U = {1}` for zone `0`, earn `17/2` by moving and `9`
by staying, so the social state is no stationary equilibrium. -/
example : (0 < wParams.δIA ∧ 0 < wParams.δRI ∧ 0 < wParams.δRU ∧ 0 < wParams.α ∧
      wParams.α < 1 ∧ 0 < wParams.cMig) ∧
    (Monotone wParams.o ∧ wParams.o 0 = 0 ∧ ∀ a, 0 ≤ wParams.o a) ∧
    (∀ s z, Monotone (wParams.c s z)) ∧ (∀ s z a, 0 ≤ wParams.c s z a) ∧
    (∀ z a, wParams.c .S z a ≤ wParams.c .I z a ∧ wParams.c .A z a = wParams.c .S z a ∧
      wParams.c .U z a = wParams.c .S z a ∧ wParams.c .R z a ≤ wParams.c .S z a) ∧
    (∀ z, wDist.weights (.A, z) = 0 ∧ wDist.weights (.I, z) = 0 ∧
      wDist.weights (.U, z) = 0) ∧
    (∀ s z, z ∈ leaveZones wParams s → wDist.weights (s, z) = 0) ∧
    (∀ s, FollowsRule wParams rulePolicy s) ∧ SharesUnawarePolicy rulePolicy ∧
    deviationReward wParams rulePolicy wDist (.U, 1) (0, 0) = 17 / 2 ∧
    deviationReward wParams rulePolicy wDist (.U, 1) (0, 1) = 9 ∧
    rulePolicy (.U, 1) ∉ bestResponse wParams rulePolicy wDist (.U, 1) ∧
    ¬ IsStationaryEquilibrium wParams rulePolicy wDist := by
  have hmove := w_deviationReward_U1 rulePolicy rule_value_R (0, 0)
  have hstay := w_deviationReward_U1 rulePolicy rule_value_R (0, 1)
  norm_num at hmove hstay
  have hU : rulePolicy (.U, 1) ∉ bestResponse wParams rulePolicy wDist (.U, 1) := by
    rw [mem_bestResponse_iff]
    intro h
    have := h (0, 0) (by simp [rulePolicy, ruleAction, StdSimplex.weights_single]) (0, 1)
    rw [hmove, hstay] at this
    norm_num at this
  refine ⟨by norm_num [w_fields], ⟨fun a b h => ?_, by simp [w_fields], fun a => ?_⟩,
    fun s z a b h => ?_, fun s z a => ?_, fun z a => ?_, w_diseaseFree, w_dist_leaveZones,
    rule_followsRule, fun z => ?_, hmove, hstay, hU, fun h => hU (h.1 _)⟩
  · simp only [w_fields]
    exact_mod_cast h
  · simp [w_fields]
  · have hab : ((a : ℕ) : ℝ) ≤ ((b : ℕ) : ℝ) := by exact_mod_cast h
    simp only [w_fields]
    split_ifs <;> linarith
  · simp only [w_fields]
    split_ifs <;> positivity
  · simp only [w_fields]
    refine ⟨?_, by simp, by simp, ?_⟩ <;> split_ifs <;> simp
  · simp [rulePolicy, ruleAction, wAction]

/-- The infection formula at a distribution with infected agents: with all agents asymptomatic
and in zone `0`, where `wPolicy` activates them with degree `1`, the masses of activity there are
`e^A_0 = e_0 = 1`, so `γ^A_0 = 1 / (1 + 1/100) = 100/101`, `γ^I_0 = 0`, and a susceptible agent
with activation degree `1` stays susceptible with `1 - (1/5) (100/101) = 81/101` and becomes
asymptomatic with `20/101`. -/
example : infectionProb wParams wPolicy (StdSimplex.single (.A, 0)) .S 0 1 .S = 81 / 101 ∧
    infectionProb wParams wPolicy (StdSimplex.single (.A, 0)) .S 0 1 .A = 20 / 101 := by
  have hact : ∀ s : Infection, stateActivity wPolicy (StdSimplex.single (.A, 0)) s 0 =
      if s = .A then 1 else 0 := by
    intro s
    simp only [stateActivity, StdSimplex.weights_single, Finsupp.single_apply,
      StochasticPolicy.prob, w_weights, Fintype.sum_prod_type, Fin.sum_univ_two]
    cases s <;> simp [wAction]
  have hq : escapeProb wParams wPolicy (StdSimplex.single (.A, 0)) 0 = 81 / 101 := by
    simp only [escapeProb, encounterProb, activity, sum_infection, hact]
    norm_num [wParams]
  simp only [infectionProb, hq]
  norm_num

end DomainsTest.Biology.Epidemiology.SAIRActivationMigration
