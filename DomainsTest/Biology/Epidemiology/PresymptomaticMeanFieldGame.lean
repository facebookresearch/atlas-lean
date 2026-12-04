/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.PresymptomaticMeanFieldGame

/-!
# Tests for the presymptomatic-spread epidemic mean-field game

The agent parameters `λ^{SA} = 2`, `λ^{AI} = λ^{IR} = λ^{ID} = 1`, `γ = 1`, `φ(r) = 0`, `φ(d) = 2`
give `φ̄(i) = 1 > 0`, `φ̄(a) = 1/2` and `β^crit = α` for `λ^{SA} φ̄(a) = 1`. With `α = 1/2`: below
the threshold (`β = 1/4`) full activity of a susceptible is optimal with value `-1/6`, above it
(`β = 3/4`) isolation is optimal with value `0` and the optimal activity vanishes almost
everywhere, and at the threshold (`β = 1/2`) the half-active stationary law is optimal too.
Infected agents isolate with values `1/2` and `1`. A population of two attributes (a finite
case of the countable attribute types) has the isolating equilibrium, and with no infectious
activity its feedback law is optimal also from a presymptomatic start. Also concrete values of
`generator`, `isolatingLaw`, `cost` and `IsStateActivityLaw` for an agent recovered at time `0`,
whose cost is `φ(r)`, also for `φ(r) = 5`.
-/

open MeasureTheory Set

namespace DomainsTest.Biology.Epidemiology.PresymptomaticMeanFieldGame

open Domains.Biology.Epidemiology.PresymptomaticMeanFieldGame

-- Agent parameters `λ^{SA} = 2`, `λ^{AI} = λ^{IR} = λ^{ID} = 1`, `γ = 1`, `φ(r) = 0`, `φ(d) = 2`.
noncomputable def params : AgentParams where
  rateSA := 2
  rateAI := 1
  rateIR := 1
  rateID := 1
  discount := 1
  terminalCost := fun x => if x = .d then 2 else 0
  rateSA_nonneg := by norm_num
  rateAI_nonneg := by norm_num
  rateIR_nonneg := by norm_num
  rateID_nonneg := by norm_num
  discount_pos := by norm_num

/-- The values of isolated infected agents: `φ̄(i) = (1 + 0 + 2) / 3 = 1` and
`φ̄(a) = φ̄(i) / 2 = 1/2`. -/
example : phiBarI params = 1 ∧ phiBarA params = 1 / 2 := by
  norm_num [phiBarI, phiBarA, healthCost, params]

-- `κ = λ^{SA} β φ̄(a) = β` for these parameters.
theorem kappa_eq (β : ℝ) : params.rateSA * β * phiBarA params = β := by
  norm_num [phiBarI, phiBarA, healthCost, params]
  ring

/-- `β^crit = α / (λ^{SA} φ̄(a)) = α`: `β = 1/4` is below the threshold for `α = 1/2`. -/
example : (1 / 4 : ℝ) < 1 / 2 / (params.rateSA * phiBarA params) := by
  rw [lt_crit_iff params (by rw [show params.rateSA * phiBarA params = 1 by
    simpa using kappa_eq 1]; norm_num), kappa_eq]
  norm_num

/-- Below the threshold (`β = 1/4`, `α = 1/2`), full activity of a susceptible is optimal, with
value `(1/4 - 1/2) / (2 · 1/4 + 1) = -1/6`. -/
example : IsOptimalFrom params (fun _ => 1 / 4) (fun _ => 1 / 2) (isolatingLaw 1)
    (Pi.single .s 1) (-1 / 6) := by
  have h := ((isolation_threshold_and_equilibrium params (β := 1 / 4) (α := 1 / 2)
    (by norm_num) (by norm_num)).2.1 (by rw [kappa_eq]; norm_num)).1
  rw [kappa_eq] at h
  convert h using 1
  norm_num [params]

/-- Above the threshold (`β = 3/4`, `α = 1/2`), isolation of a susceptible is optimal with
value `0`, and every optimal law from `s` has zero susceptible activity almost everywhere. -/
example : IsOptimalFrom params (fun _ => 3 / 4) (fun _ => 1 / 2) (isolatingLaw 0)
      (Pi.single .s 1) 0 ∧
    ∀ ρ μ, IsStateActivityLaw params (fun _ => 3 / 4) ρ μ → ρ 0 = Pi.single .s 1 →
      cost params (fun _ => 1 / 2) ρ μ = 0 →
      ∀ᵐ t ∂volume.restrict (Ioi 0), μ t .s = 0 := by
  have h := (isolation_threshold_and_equilibrium params (β := 3 / 4) (α := 1 / 2)
    (by norm_num) (by norm_num)).2.2.1 (by rw [kappa_eq]; norm_num)
  refine ⟨h.1, fun ρ μ hl h0 hc => ?_⟩
  filter_upwards [h.2 ρ μ hl h0 hc] with t ht
  exact ht.2.2 (by rw [kappa_eq]; norm_num)

/-- At the threshold (`β = 1/2 = α`), the stationary law with activity `1/2` for a susceptible
also has cost `0`, the optimal value: the optimal activity of a susceptible is not unique. -/
example : ∃ ρ, IsStateActivityLaw params (fun _ => 1 / 2) ρ
      (fun t x => isolatingLaw (1 / 2) t x * ρ t x) ∧ ρ 0 = Pi.single .s 1 ∧
    cost params (fun _ => 1 / 2) ρ (fun t x => isolatingLaw (1 / 2) t x * ρ t x) = 0 := by
  obtain ⟨ρ, hl, h0, -⟩ := exists_law_isolatingLaw params (β := 1 / 2) (c := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (p₀ := Pi.single .s 1)
    fun x => by by_cases hx : x = .s <;> simp [hx]
  refine ⟨ρ, hl, h0, ?_⟩
  exact cost_eq_zero_at_threshold params (β := 1 / 2) (α := 1 / 2) (by norm_num) (by norm_num)
    (by rw [kappa_eq]) ρ _ hl h0 (Filter.Eventually.of_forall fun t => by simp [isolatingLaw])

/-- Infected agents isolate: from `a` the value is `φ̄(a) = 1/2` and from `i` it is
`φ̄(i) = 1`. -/
example : IsOptimalFrom params (fun _ => 1 / 4) (fun _ => 1 / 2) (isolatingLaw 0)
      (Pi.single .a 1) (1 / 2) ∧
    IsOptimalFrom params (fun _ => 1 / 4) (fun _ => 1 / 2) (isolatingLaw 0)
      (Pi.single .i 1) 1 := by
  have h := (isolation_threshold_and_equilibrium params (β := 1 / 4) (α := 1 / 2)
    (by norm_num) (by norm_num)).1
  have hA : phiBarA params = 1 / 2 := by norm_num [phiBarI, phiBarA, healthCost, params]
  have hI : phiBarI params = 1 := by norm_num [phiBarI, healthCost, params]
  exact ⟨hA ▸ h.1, hI ▸ h.2.1⟩

-- A second attribute, with slower recovery.
noncomputable def params₂ : AgentParams where
  rateSA := 2
  rateAI := 1
  rateIR := 1 / 2
  rateID := 1
  discount := 1
  terminalCost := fun _ => 0
  rateSA_nonneg := by norm_num
  rateAI_nonneg := by norm_num
  rateIR_nonneg := by norm_num
  rateID_nonneg := by norm_num
  discount_pos := by norm_num

/-- Two equally weighted attributes, one starting susceptible and one half susceptible and half
symptomatic: isolating infected agents and fully active susceptibles form a mean-field
equilibrium with `β = 0` and the reward `α_t = ∑_θ p(θ) (ρ_0(s; θ) + ρ_t(r; θ))`, and the
susceptible fractions stay constant. -/
example : ∃ ρ : Bool → ℝ → AgentState → ℝ,
    (∀ θ, ρ θ 0 = fun x => if θ then (if x = .s then 1 else 0)
      else (if x = .s ∨ x = .i then 1 / 2 else 0)) ∧
    IsMeanFieldEquilibrium (fun _ => 1 / 2) (fun θ => if θ then params else params₂)
      (fun _ => isolatingLaw 1) ρ (fun _ => 0)
      (fun t => ∑ θ, 1 / 2 * ((if θ then (1 : ℝ) else 1 / 2) + ρ θ t .r)) ∧
    ∀ θ t, 0 ≤ t → ρ θ t .s = if θ then 1 else 1 / 2 := by
  obtain ⟨ρ, h0, hmfe, -, hs⟩ := (isolation_threshold_and_equilibrium params (β := 0) (α := 0)
    le_rfl (by norm_num)).2.2.2.2 Bool (fun _ => 1 / 2) (fun _ => by norm_num)
    (by simpa [Fintype.sum_bool] using hasSum_fintype (fun _ : Bool => (1 / 2 : ℝ)))
    (fun θ => if θ then params else params₂)
    (fun θ x => if θ then (if x = .s then 1 else 0)
      else (if x = .s ∨ x = .i then 1 / 2 else 0))
    (fun θ x => by cases θ <;> cases x <;> norm_num)
    (fun θ => by cases θ <;> norm_num [sum_agentState])
  refine ⟨ρ, h0, ?_, fun θ t ht => by rw [hs θ t ht]; cases θ <;> simp⟩
  convert hmfe using 2 with t
  rw [tsum_fintype]
  refine Finset.sum_congr rfl fun θ _ => ?_
  cases θ <;> simp

/-- With no infectious activity and the reward `α = 1/2`, being active when susceptible and
isolating when infected is optimal also from a presymptomatic start. -/
example : ∃ v, IsOptimalFrom params (fun _ => 0) (fun _ => 1 / 2) (isolatingLaw 1)
    (Pi.single .a 1) v :=
  isOptimalFrom_noInfection params measurable_const (fun _ _ => by norm_num)
    (fun _ _ => by norm_num) fun x => by by_cases hx : x = .a <;> simp [hx]

/-- The generator has rate `λ^{SA} b` from `s` to `a`, and is a rate matrix for `b ≥ 0`. -/
example : generator params (1 / 2) .s .a = 1 ∧ generator params (1 / 2) .s .s = -1 ∧
    ProbabilityTheory.IsRateMatrix (generator params (1 / 2)) :=
  ⟨by norm_num [generator, params], by norm_num [generator, params],
    isRateMatrix_generator params (by norm_num)⟩

/-- The stationary law `isolatingLaw c` has activity `c` in `s` and `0` elsewhere, and is a
feedback law for `c ∈ [0, 1]`. -/
example : isolatingLaw (1 / 3) 5 .s = 1 / 3 ∧ isolatingLaw (1 / 3) 5 .i = 0 ∧
    IsFeedbackLaw (isolatingLaw (1 / 3)) :=
  ⟨by simp [isolatingLaw], by simp [isolatingLaw],
    isFeedbackLaw_isolatingLaw (by norm_num) (by norm_num)⟩

-- The weights of an agent recovered at time `0`, with no activity.
def recovered : ℝ → AgentState → ℝ := fun _ x => if x = .r then 1 else 0

-- An agent recovered at time `0` has a state–activity law under any mean field, and its cost is
-- the terminal cost `φ(r)`.
theorem recovered_law (m : AgentParams) (β α : ℝ → ℝ) :
    IsStateActivityLaw m β recovered (fun _ _ => 0) ∧
      cost m α recovered (fun _ _ => 0) = m.terminalCost .r := by
  refine ⟨⟨fun x => continuousOn_const, fun x => measurable_const, fun _ _ _ => le_rfl,
    fun _ _ x => by unfold recovered; split_ifs <;> norm_num, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;>
    simp [recovered, cost]

/-- For the parameters above, the cost of an agent recovered at time `0` is `φ(r) = 0`. -/
example (β α : ℝ → ℝ) : cost params α recovered (fun _ _ => 0) = 0 := by
  rw [(recovered_law params β α).2]; simp [params]

-- The parameters above with the terminal cost `φ(r) = 5`.
noncomputable def paramsR : AgentParams := { params with terminalCost := fun x =>
  if x = .r then 5 else if x = .d then 2 else 0 }

/-- With `φ(r) = 5`, the cost of an agent recovered at time `0` is `5`, the term `ρ₀(r) φ(r)`. -/
example (β α : ℝ → ℝ) : cost paramsR α recovered (fun _ _ => 0) = 5 := by
  rw [(recovered_law paramsR β α).2]; simp [paramsR]

end DomainsTest.Biology.Epidemiology.PresymptomaticMeanFieldGame
