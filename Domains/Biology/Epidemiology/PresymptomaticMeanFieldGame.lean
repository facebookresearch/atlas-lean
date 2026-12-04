/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.Semigroup
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Isolation threshold in an epidemic mean-field game

Each agent of the mean-field game of Olmez et al. has an epidemiological state in
`{s, a, i, r, d}` (susceptible, presymptomatic, symptomatic, recovered, dead) that moves as a
continuous-time Markov chain: `s → a` at rate `λ^{SA} β_t U_t`, where `U_t ∈ [0, 1]` is the
agent's activity and `β_t` the average activity of infectious agents, then `a → i`, `i → r` and
`i → d` at the fixed rates `λ^{AI}`, `λ^{IR}`, `λ^{ID}`. The agent minimises the discounted cost
`J = E(∫_0^T e^{-γt} (c^h(X_t) + c^a(X_t) U_t - α_t U_t) dt + e^{-γT} φ(X_T))` up to absorption
in `{r, d}`, where `α_t` is the average activity of the population.

## Encoding

The chain is described by its law. For a control and initial weights summing to `1`, the state
weights `ρ_t(x)` are the marginal of the source's joint law `ρ_t(x, u)` of `(X_t, U_t)` and the
activity weights are `μ_t(x) = ∫₀¹ u ρ_t(x, u) du`; a feedback law `U_t = u(t, X_t)` has
`μ_t(x) = u(t, x) ρ_t(x)`. The forward equations (2a)–(2b) with `0 ≤ μ ≤ ρ`
(`IsStateActivityLaw`) are the source's model of the weights of a control, taken as such: they
are not derived here from a chain built on a probability space. That the cost `J` of a control is
the integral `cost` of its weights is a standard computation from the source's `J`, not stated by
the source. In `cost`, the running cost `c(x, u; α) = c^h(x) + c^a(x) u - α u` is integrated
against the weights of `s`, `a` and `i`, and the terminal cost `e^{-γT} φ(X_T)` against the
discounted absorption fluxes `λ^{IR} ρ_t(i)` into `r` and `λ^{ID} ρ_t(i)` into `d`, and as `φ(x)`
for initial weight in an absorbing state `x` (`T = 0`). A control enters the law and the cost only
through `μ`, so the optimisation runs over all state–activity laws, Markov or not; the source's
admissible controls (fully observed: adapted to `σ(X_t)`, that is feedback laws) give the laws
with `μ_t(x) = u(t, x) ρ_t(x)`.
A feedback law is optimal from an initial law, with a value (`IsOptimalFrom`), when its laws
attain the least cost of all state–activity laws from that initial law. An equilibrium of the
infectious activity for a given reward `α` (`IsEquilibriumForReward`) is the best-response part
of the source's Definition 1, restricted to feedback laws: `β` is a measurable `[0, 1]`-valued
process, `α` is measurable and bounded, each attribute's feedback law is optimal given `(β, α)`
from that attribute's initial law, and `β` is the `p`-weighted activity of the infectious agents
under the population flows of those laws (1a). A mean-field equilibrium
(`IsMeanFieldEquilibrium`), the source's Definition 1, is such an equilibrium in which `α` is also
the `p`-weighted activity of the population (1b), the recovered counted as active.

## Main definitions

* `AgentParams`: the rates, the discount and the terminal cost of an agent.
* `IsStateActivityLaw`: state and activity weights solving the forward equations.
* `cost`: the discounted cost of state and activity weights.
* `IsOptimalFrom`: a feedback law that is optimal from an initial law, with its value.
* `IsEquilibriumForReward`: an equilibrium of the infectious activity, for a given activity
  reward, of feedback laws over a set of attributes with weights summing to `1`.
* `IsMeanFieldEquilibrium`: a mean-field equilibrium, in which the reward is also the
  population's activity.

## Main results

* `isolation_threshold_and_equilibrium`: Propositions 1 and 2 of the source. Under a constant
  mean field `β ≥ 0`, `α < 1`, infected agents isolate, with values `φ̄(a)` and `φ̄(i)`; with
  `κ = λ^{SA} β φ̄(a)`, a susceptible agent is fully active, with value
  `(κ - α) / (λ^{SA} β + γ)`, if `κ < α`, and isolates, with value `0`, if `α ≤ κ`; the optimal
  activity is unique almost everywhere when `κ ≠ α`, and infected states isolate almost
  everywhere under every optimal law; and `κ < α` is `β < β^crit = α / (λ^{SA} φ̄(a))` when
  `λ^{SA} φ̄(a) > 0`. For any initial distributions of countably many attributes with a
  probability mass function, isolating infected agents and fully active susceptibles form a
  mean-field equilibrium with `β = 0`, a constant susceptible fraction and
  `α_t = ∑_θ p(θ) (ρ_0(s; θ) + ρ_t(r; θ)) ∈ [0, 1]`.
* `cost_eq_zero_at_threshold` (derived here, not stated in the source): at `κ = α`, every law of
  a susceptible agent whose infected states isolate almost everywhere has the optimal cost `0`,
  so every activity of a susceptible agent is optimal there.
* `isOptimalFrom_noInfection` (after Proposition 2(1) of the source): with `β = 0` and a
  measurable reward in `[0, 1]`, being active when susceptible and isolating when infected is
  optimal from every nonnegative initial law.

## Implementation notes

The proofs use the discounted (Laplace) forms `γ L[ρ(x)] = ρ_0(x) + L[ρ'(x)]` of the forward
equations, where `L[f] = ∫_{(0,∞)} e^{-γt} f(t) dt`, obtained by integrating by parts against
`e^{-γt}` with Mathlib's integration by parts for absolutely continuous functions. They turn the
cost into `(λ^{SA} φ̄(a) β - α) L[μ(s)] + (1 - α) L[μ(a) + μ(i)] + ∑_{x ≠ s} φ̄(x) ρ_0(x)`, with
`φ̄(r) = φ(r)` and `φ̄(d) = φ(d)`, and bound `L[μ(s)] ≤ ρ_0(s) / (γ + λ^{SA} β)`. The laws of
stationary feedback laws are `ρ_t = ρ_0 exp (t Q)` for the chain's generator `Q`
(`ProbabilityTheory.ctmcTransition`).

## References

* S. Y. Olmez, S. Aggarwal, J. W. Kim, E. Miehling, T. Başar, M. West and P. G. Mehta,
  "Modeling Presymptomatic Spread in Epidemics via Mean-Field Games", 2022 American Control
  Conference (ACC), 3648–3655; arXiv:2111.10422v1: Sections II–III, Definition 1,
  Propositions 1 and 2, Remarks 2–4 and Appendix A.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Finset Matrix ProbabilityTheory
open scoped Interval

namespace Domains.Biology.Epidemiology.PresymptomaticMeanFieldGame

-- The epidemiological states: susceptible, presymptomatic (infectious, without symptoms),
-- symptomatic, recovered and dead.
inductive AgentState
  /-- Susceptible. -/
  | s
  /-- Presymptomatic: infectious, without symptoms. -/
  | a
  /-- Symptomatic. -/
  | i
  /-- Recovered. -/
  | r
  /-- Dead. -/
  | d
  deriving DecidableEq

instance : Fintype AgentState where
  elems := {.s, .a, .i, .r, .d}
  complete x := by cases x <;> simp

/-- **Agent parameters of the presymptomatic-spread epidemic mean-field game.** The infection
rate `λ^{SA}` (`rateSA`), the rate `λ^{AI}` (`rateAI`) from presymptomatic to symptomatic, the
recovery and death rates `λ^{IR}` and `λ^{ID}` (`rateIR`, `rateID`) of a symptomatic agent, the
discount `γ` (`discount`) and the terminal cost `φ` (`terminalCost`, used at `r` and `d`). The
rates are nonnegative and `γ > 0`. An attribute of the agents, such as age, is modelled by one
structure per attribute.

Source: S. Y. Olmez, S. Aggarwal, J. W. Kim, E. Miehling, T. Başar, M. West and P. G. Mehta,
"Modeling Presymptomatic Spread in Epidemics via Mean-Field Games", arXiv:2111.10422v1,
Section II.A and Fig. 1 (the transition graph and its rates, the discount and the terminal
cost; the rates on `{a, i, r, d}` depend on the attribute). -/
structure AgentParams where
  /-- The infection rate `λ^{SA}`: infection happens at rate `λ^{SA} β_t U_t`. -/
  rateSA : ℝ
  /-- The rate `λ^{AI}` from presymptomatic to symptomatic. -/
  rateAI : ℝ
  /-- The recovery rate `λ^{IR}` of a symptomatic agent. -/
  rateIR : ℝ
  /-- The death rate `λ^{ID}` of a symptomatic agent. -/
  rateID : ℝ
  /-- The discount `γ`. -/
  discount : ℝ
  /-- The terminal cost `φ`, used at `r` and `d`. -/
  terminalCost : AgentState → ℝ
  /-- The infection rate is nonnegative. -/
  rateSA_nonneg : 0 ≤ rateSA
  /-- The rate from presymptomatic to symptomatic is nonnegative. -/
  rateAI_nonneg : 0 ≤ rateAI
  /-- The recovery rate is nonnegative. -/
  rateIR_nonneg : 0 ≤ rateIR
  /-- The death rate is nonnegative. -/
  rateID_nonneg : 0 ≤ rateID
  /-- The discount is positive. -/
  discount_pos : 0 < discount

-- The health cost `c^h`: `1` in the symptomatic state and `0` elsewhere.
def healthCost : AgentState → ℝ
  | .i => 1
  | _ => 0

-- The altruistic cost `c^a`: `1` in the infectious states `a` and `i` and `0` elsewhere.
def altruisticCost : AgentState → ℝ
  | .a => 1
  | .i => 1
  | _ => 0

-- `φ̄(i) = (c^h(i) + λ^{IR} φ(r) + λ^{ID} φ(d)) / (γ + λ^{IR} + λ^{ID})`, the value of an isolated
-- symptomatic agent.
noncomputable def phiBarI (m : AgentParams) : ℝ :=
  (healthCost .i + m.rateIR * m.terminalCost .r + m.rateID * m.terminalCost .d) /
    (m.discount + m.rateIR + m.rateID)

-- `φ̄(a) = λ^{AI} / (γ + λ^{AI}) φ̄(i)`, the value of an isolated presymptomatic agent.
noncomputable def phiBarA (m : AgentParams) : ℝ :=
  m.rateAI / (m.discount + m.rateAI) * phiBarI m

/-- **State–activity law of an agent in the presymptomatic-spread epidemic mean-field game.**
For agent parameters `m` and an infectious-activity process `β`, the state weights `ρ t x` and
activity weights `μ t x` on the states `x ∈ {s, a, i, r, d}` form a state–activity law when, for
`t ≥ 0`, `0 ≤ μ t x ≤ ρ t x`, each `t ↦ ρ t x` is continuous on `[0, ∞)`, each `t ↦ μ t x` is
measurable, and the forward equations hold in integrated form:
`ρ_t(s) = ρ_0(s) - ∫₀ᵗ λ^{SA} β μ(s)`, `ρ_t(a) = ρ_0(a) + ∫₀ᵗ (λ^{SA} β μ(s) - λ^{AI} ρ(a))`,
`ρ_t(i) = ρ_0(i) + ∫₀ᵗ (λ^{AI} ρ(a) - (λ^{IR} + λ^{ID}) ρ(i))`, `ρ_t(r) = ρ_0(r) + ∫₀ᵗ λ^{IR} ρ(i)`
and `ρ_t(d) = ρ_0(d) + ∫₀ᵗ λ^{ID} ρ(i)`. The definition takes any real data, and an interval
integral of a non-integrable function is `0`.

Source: Olmez et al., arXiv:2111.10422v1, Section II.B, equations (2a)–(2b), with the
transition graph of Fig. 1 and the notation of (1a)–(1b). -/
structure IsStateActivityLaw (m : AgentParams) (β : ℝ → ℝ) (ρ μ : ℝ → AgentState → ℝ) :
    Prop where
  /-- Each state weight is continuous on `[0, ∞)`. -/
  continuousOn : ∀ x, ContinuousOn (fun t => ρ t x) (Ici 0)
  /-- Each activity weight is measurable. -/
  measurable : ∀ x, Measurable fun t => μ t x
  /-- The activity weights are nonnegative for `t ≥ 0`. -/
  activity_nonneg : ∀ t, 0 ≤ t → ∀ x, 0 ≤ μ t x
  /-- The activity weights are at most the state weights for `t ≥ 0`. -/
  activity_le : ∀ t, 0 ≤ t → ∀ x, μ t x ≤ ρ t x
  /-- The susceptible equation. -/
  s_eq : ∀ t, 0 ≤ t → ρ t .s = ρ 0 .s - ∫ τ in (0 : ℝ)..t, m.rateSA * β τ * μ τ .s
  /-- The presymptomatic equation. -/
  a_eq : ∀ t, 0 ≤ t →
    ρ t .a = ρ 0 .a + ∫ τ in (0 : ℝ)..t, (m.rateSA * β τ * μ τ .s - m.rateAI * ρ τ .a)
  /-- The symptomatic equation. -/
  i_eq : ∀ t, 0 ≤ t → ρ t .i =
    ρ 0 .i + ∫ τ in (0 : ℝ)..t, (m.rateAI * ρ τ .a - (m.rateIR + m.rateID) * ρ τ .i)
  /-- The recovered equation. -/
  r_eq : ∀ t, 0 ≤ t → ρ t .r = ρ 0 .r + ∫ τ in (0 : ℝ)..t, m.rateIR * ρ τ .i
  /-- The dead equation. -/
  d_eq : ∀ t, 0 ≤ t → ρ t .d = ρ 0 .d + ∫ τ in (0 : ℝ)..t, m.rateID * ρ τ .i

/-- **Discounted cost of a state–activity law in the presymptomatic-spread mean-field game.**
For agent parameters `m`, an activity-reward process `α` and state and activity weights `ρ`,
`μ`, the cost is `∫_{(0,∞)} e^{-γt} (∑_{x ∈ {s,a,i}} (c^h(x) ρ_t(x) + (c^a(x) - α_t) μ_t(x))`
`+ (λ^{IR} φ(r) + λ^{ID} φ(d)) ρ_t(i)) dt + ρ_0(r) φ(r) + ρ_0(d) φ(d)`, with the health costs
`c^h(s) = c^h(a) = 0`, `c^h(i) = 1` and the altruistic costs `c^a(s) = 0`, `c^a(a) = c^a(i) = 1`.
The integral over `(0, ∞)` is the Bochner integral, `0` when the integrand is not integrable.

Source: Olmez et al., arXiv:2111.10422v1, Section II.A and Fig. 1(b) (the cost `J`, the running
cost `c`, the cost table and the stopping time `T`). -/
noncomputable def cost (m : AgentParams) (α : ℝ → ℝ) (ρ μ : ℝ → AgentState → ℝ) : ℝ :=
  (∫ t in Ioi 0, Real.exp (-(m.discount * t)) *
      ((∑ x ∈ ({.s, .a, .i} : Finset AgentState),
          (healthCost x * ρ t x + (altruisticCost x - α t) * μ t x)) +
        (m.rateIR * m.terminalCost .r + m.rateID * m.terminalCost .d) * ρ t .i)) +
    ρ 0 .r * m.terminalCost .r + ρ 0 .d * m.terminalCost .d

/-! ### Analytic helpers -/

-- Discounted integral over `(0, ∞)`.
private noncomputable def disc (γ : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∫ t in Ioi 0, Real.exp (-(γ * t)) * f t

private theorem integrableOn_disc {γ C : ℝ} (hγ : 0 < γ) {f : ℝ → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (Ioi 0))) (hb : ∀ t, 0 ≤ t → |f t| ≤ C) :
    IntegrableOn (fun t => Real.exp (-(γ * t)) * f t) (Ioi 0) := by
  have he : IntegrableOn (fun t : ℝ => Real.exp (-(γ * t))) (Ioi 0) := by
    simpa only [neg_mul] using exp_neg_integrableOn_Ioi 0 hγ
  refine Integrable.mul_bdd he hf (c := C) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  simpa [Real.norm_eq_abs] using hb t (le_of_lt ht)

-- Laplace identity for `h t = C + ∫₀ᵗ g` (`t ≥ 0`), with `g` interval integrable, `e^{-γt} g` and
-- `e^{-γt} h` integrable on `(0, ∞)` and `e^{-γt} h t → 0`: `γ L[h] = C + L[g]`.
private theorem disc_eq_of_integral {γ C : ℝ} {g h : ℝ → ℝ}
    (hg : ∀ t, 0 ≤ t → IntervalIntegrable g volume 0 t)
    (hgi : IntegrableOn (fun t => Real.exp (-(γ * t)) * g t) (Ioi 0))
    (hhi : IntegrableOn (fun t => Real.exp (-(γ * t)) * h t) (Ioi 0))
    (hh : ∀ t, 0 ≤ t → h t = C + ∫ τ in (0 : ℝ)..t, g τ)
    (hlim : Tendsto (fun t => Real.exp (-(γ * t)) * h t) atTop (𝓝 0)) :
    γ * disc γ h = C + disc γ g := by
  set F : ℝ → ℝ := fun t => Real.exp (-(γ * t)) with hFdef
  set H : ℝ → ℝ := fun t => C + ∫ τ in (0 : ℝ)..t, g τ with hHdef
  have hFd : ∀ t, HasDerivAt F (-γ * F t) t := by
    intro t
    have := ((hasDerivAt_id t).const_mul γ).neg.exp
    simpa [hFdef, mul_comm] using this
  have key : ∀ T, 0 ≤ T → γ * ∫ t in (0 : ℝ)..T, F t * h t =
      C + (∫ t in (0 : ℝ)..T, F t * g t) - F T * h T := by
    intro T hT
    have hFac : AbsolutelyContinuousOnInterval F 0 T :=
      (Real.contDiff_exp.comp
        ((contDiff_id.const_smul γ).neg)).contDiffOn.absolutelyContinuousOnInterval
    have hHac : AbsolutelyContinuousOnInterval H 0 T :=
      (contDiffOn_const.absolutelyContinuousOnInterval).fun_add
        ((hg T hT).absolutelyContinuousOnInterval_intervalIntegral (by simp))
    have ibp := hFac.integral_mul_deriv_eq_deriv_mul hHac
    have hdH : ∀ᵐ x, x ∈ Ι (0 : ℝ) T → F x * deriv H x = F x * g x := by
      filter_upwards [(hg T hT).ae_hasDerivAt_integral] with x hx hxI
      have hx' := (hx (uIoc_subset_uIcc hxI) 0 (by simp)).const_add C
      rw [hx'.deriv]
    rw [intervalIntegral.integral_congr_ae hdH] at ibp
    have hdF : ∀ x, deriv F x * H x = -γ * (F x * H x) := by
      intro x; rw [(hFd x).deriv]; ring
    simp_rw [hdF] at ibp
    rw [intervalIntegral.integral_const_mul] at ibp
    have hHh : ∀ x ∈ uIcc (0 : ℝ) T, F x * H x = F x * h x := by
      intro x hx
      rw [uIcc_of_le hT] at hx
      rw [hh x hx.1]
    rw [intervalIntegral.integral_congr hHh] at ibp
    have hH0 : H 0 = C := by simp [hHdef]
    have hF0 : F 0 = 1 := by simp [hFdef]
    have hHT : H T = h T := (hh T hT).symm
    rw [hH0, hF0, hHT] at ibp
    linarith
  have hlimL : Tendsto (fun T => γ * ∫ t in (0 : ℝ)..T, F t * h t) atTop
      (𝓝 (γ * ∫ t in Ioi 0, F t * h t)) :=
    (intervalIntegral_tendsto_integral_Ioi 0 hhi tendsto_id).const_mul γ
  have hlimR : Tendsto (fun T => C + (∫ t in (0 : ℝ)..T, F t * g t) - F T * h T) atTop
      (𝓝 (C + (∫ t in Ioi 0, F t * g t) - 0)) :=
    ((intervalIntegral_tendsto_integral_Ioi 0 hgi tendsto_id).const_add C).sub hlim
  rw [sub_zero] at hlimR
  exact tendsto_nhds_unique (hlimL.congr' (by
    filter_upwards [eventually_ge_atTop 0] with T hT
    exact key T hT)) hlimR

-- A function that is nonnegative on `[0, ∞)`, with integrable discounted function and zero
-- discounted integral, vanishes almost everywhere on `(0, ∞)`.
private theorem ae_eq_zero_of_disc_eq_zero {γ : ℝ} {f : ℝ → ℝ}
    (hf : ∀ t, 0 ≤ t → 0 ≤ f t)
    (hi : IntegrableOn (fun t => Real.exp (-(γ * t)) * f t) (Ioi 0)) (h0 : disc γ f = 0) :
    ∀ᵐ t ∂volume.restrict (Ioi 0), f t = 0 := by
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi 0)] fun t => Real.exp (-(γ * t)) * f t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (Real.exp_pos _).le (hf t (le_of_lt ht))
  have := (integral_eq_zero_iff_of_nonneg_ae hnn hi).1 h0
  filter_upwards [this] with t ht
  simpa [(Real.exp_pos _).ne'] using ht

private theorem disc_nonneg {γ : ℝ} {f : ℝ → ℝ} (hf : ∀ t, 0 ≤ t → 0 ≤ f t) :
    0 ≤ disc γ f := by
  refine setIntegral_nonneg measurableSet_Ioi fun t ht => ?_
  exact mul_nonneg (Real.exp_pos _).le (hf t (le_of_lt ht))

private theorem disc_mono {γ : ℝ} {f g : ℝ → ℝ}
    (hf : IntegrableOn (fun t => Real.exp (-(γ * t)) * f t) (Ioi 0))
    (hg : IntegrableOn (fun t => Real.exp (-(γ * t)) * g t) (Ioi 0))
    (hfg : ∀ t, 0 ≤ t → f t ≤ g t) : disc γ f ≤ disc γ g := by
  refine setIntegral_mono_on hf hg measurableSet_Ioi fun t ht => ?_
  exact mul_le_mul_of_nonneg_left (hfg t (le_of_lt ht)) (Real.exp_pos _).le

private theorem disc_const_mul (γ c : ℝ) (f : ℝ → ℝ) :
    disc γ (fun t => c * f t) = c * disc γ f := by
  unfold disc
  rw [← integral_const_mul]
  congr 1
  ext t
  ring

private theorem disc_add {γ : ℝ} {f g : ℝ → ℝ}
    (hf : IntegrableOn (fun t => Real.exp (-(γ * t)) * f t) (Ioi 0))
    (hg : IntegrableOn (fun t => Real.exp (-(γ * t)) * g t) (Ioi 0)) :
    disc γ (fun t => f t + g t) = disc γ f + disc γ g := by
  simp only [disc, mul_add]
  exact integral_add hf hg

private theorem disc_sub {γ : ℝ} {f g : ℝ → ℝ}
    (hf : IntegrableOn (fun t => Real.exp (-(γ * t)) * f t) (Ioi 0))
    (hg : IntegrableOn (fun t => Real.exp (-(γ * t)) * g t) (Ioi 0)) :
    disc γ (fun t => f t - g t) = disc γ f - disc γ g := by
  simp only [disc, mul_sub]
  exact integral_sub hf hg

private theorem integrableOn_disc_add {γ : ℝ} {f g : ℝ → ℝ}
    (hf : IntegrableOn (fun t => Real.exp (-(γ * t)) * f t) (Ioi 0))
    (hg : IntegrableOn (fun t => Real.exp (-(γ * t)) * g t) (Ioi 0)) :
    IntegrableOn (fun t => Real.exp (-(γ * t)) * (f t + g t)) (Ioi 0) :=
  IntegrableOn.congr_fun (hf.add hg) (fun t _ => by simp only [Pi.add_apply]; ring)
    measurableSet_Ioi

private theorem integrableOn_disc_const_mul {γ : ℝ} (c : ℝ) {f : ℝ → ℝ}
    (hf : IntegrableOn (fun t => Real.exp (-(γ * t)) * f t) (Ioi 0)) :
    IntegrableOn (fun t => Real.exp (-(γ * t)) * (c * f t)) (Ioi 0) :=
  IntegrableOn.congr_fun (hf.const_mul c) (fun t _ => by ring) measurableSet_Ioi

private theorem tendsto_disc_zero {γ C : ℝ} (hγ : 0 < γ) {h : ℝ → ℝ}
    (hb : ∀ t, 0 ≤ t → |h t| ≤ C) :
    Tendsto (fun t => Real.exp (-(γ * t)) * h t) atTop (𝓝 0) := by
  have h1 : Tendsto (fun t => Real.exp (-(γ * t)) * C) atTop (𝓝 (0 * C)) :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hγ)).mul_const C
  rw [zero_mul] at h1
  refine squeeze_zero_norm' ?_ h1
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left (hb t ht) (Real.exp_pos _).le

-- The sum over the five states.
theorem sum_agentState (f : AgentState → ℝ) :
    ∑ x, f x = f .s + f .a + f .i + f .r + f .d := by
  rw [show (Finset.univ : Finset AgentState) = {.s, .a, .i, .r, .d} from rfl]
  simp [add_assoc]

namespace IsStateActivityLaw

variable {m : AgentParams} {β : ℝ → ℝ} {ρ μ : ℝ → AgentState → ℝ}

-- The state weights are nonnegative for `t ≥ 0`.
theorem nonneg (h : IsStateActivityLaw m β ρ μ) {t : ℝ} (ht : 0 ≤ t) (x : AgentState) :
    0 ≤ ρ t x :=
  (h.activity_nonneg t ht x).trans (h.activity_le t ht x)

private theorem intervalIntegrable_rho (h : IsStateActivityLaw m β ρ μ) (x : AgentState) {t : ℝ}
    (ht : 0 ≤ t) (c : ℝ) : IntervalIntegrable (fun τ => c * ρ τ x) volume 0 t :=
  (continuousOn_const.mul ((h.continuousOn x).mono (by
    rw [uIcc_of_le ht]; exact Icc_subset_Ici_self))).intervalIntegrable

private theorem intervalIntegrable_flux (h : IsStateActivityLaw m β ρ μ) (hβ : Measurable β)
    {B : ℝ} (hβb : ∀ t, 0 ≤ t → |β t| ≤ B) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (fun τ => m.rateSA * β τ * μ τ .s) volume 0 t := by
  refine IntervalIntegrable.mono_fun' (g := fun τ => (|m.rateSA| * B) * ρ τ .s)
    (h.intervalIntegrable_rho .s ht _) ?_ ?_
  · exact ((measurable_const.mul hβ).mul (h.measurable .s)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_uIoc] with τ hτ
    rw [uIoc_of_le ht] at hτ
    have hτ0 : 0 ≤ τ := le_of_lt hτ.1
    have h1 := hβb τ hτ0
    have h2 : |μ τ .s| ≤ ρ τ .s := by
      rw [abs_of_nonneg (h.activity_nonneg τ hτ0 _)]; exact h.activity_le τ hτ0 _
    simp only [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)) h2 (abs_nonneg _)
      (mul_nonneg (abs_nonneg _) ((abs_nonneg _).trans h1))

-- For `β` measurable and bounded on `[0, ∞)`, the total weight is conserved for `t ≥ 0`.
theorem sum_eq (h : IsStateActivityLaw m β ρ μ) (hβ : Measurable β) {B : ℝ}
    (hβb : ∀ t, 0 ≤ t → |β t| ≤ B) {t : ℝ} (ht : 0 ≤ t) : ∑ x, ρ t x = ∑ x, ρ 0 x := by
  have hf := h.intervalIntegrable_flux hβ hβb ht
  have ha := h.intervalIntegrable_rho .a ht m.rateAI
  have hi := h.intervalIntegrable_rho .i ht (m.rateIR + m.rateID)
  have hir := h.intervalIntegrable_rho .i ht m.rateIR
  have hid := h.intervalIntegrable_rho .i ht m.rateID
  have hsplit : (∫ τ in (0 : ℝ)..t, (m.rateIR + m.rateID) * ρ τ .i) =
      (∫ τ in (0 : ℝ)..t, m.rateIR * ρ τ .i) + ∫ τ in (0 : ℝ)..t, m.rateID * ρ τ .i := by
    rw [← intervalIntegral.integral_add hir hid]; congr 1; ext τ; ring
  rw [sum_agentState, sum_agentState, h.s_eq t ht, h.a_eq t ht, h.i_eq t ht, h.r_eq t ht,
    h.d_eq t ht, intervalIntegral.integral_sub hf ha, intervalIntegral.integral_sub ha hi, hsplit]
  ring

-- For `β` measurable and bounded on `[0, ∞)` and `t ≥ 0`, each state weight is at most the
-- initial total weight.
theorem le_sum (h : IsStateActivityLaw m β ρ μ) (hβ : Measurable β) {B : ℝ}
    (hβb : ∀ t, 0 ≤ t → |β t| ≤ B) {t : ℝ} (ht : 0 ≤ t) (x : AgentState) :
    ρ t x ≤ ∑ y, ρ 0 y := by
  rw [← h.sum_eq hβ hβb ht]
  exact Finset.single_le_sum (fun y _ => h.nonneg ht y) (Finset.mem_univ x)

private theorem integrableOn_disc_rho (h : IsStateActivityLaw m β ρ μ) (hβ : Measurable β) {B : ℝ}
    (hβb : ∀ t, 0 ≤ t → |β t| ≤ B) (x : AgentState) {c : ℝ → ℝ} (hc : Measurable c) {C : ℝ}
    (hcb : ∀ t, 0 ≤ t → |c t| ≤ C) :
    IntegrableOn (fun t => Real.exp (-(m.discount * t)) * (c t * ρ t x)) (Ioi 0) := by
  refine integrableOn_disc m.discount_pos (C := C * ∑ y, ρ 0 y) ?_ ?_
  · exact hc.aestronglyMeasurable.mul
      (((h.continuousOn x).mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
  · intro t ht
    rw [abs_mul, abs_of_nonneg (h.nonneg ht x)]
    exact mul_le_mul (hcb t ht) (h.le_sum hβ hβb ht x) (h.nonneg ht x)
      ((abs_nonneg _).trans (hcb t ht))

private theorem integrableOn_disc_mu (h : IsStateActivityLaw m β ρ μ) (hβ : Measurable β) {B : ℝ}
    (hβb : ∀ t, 0 ≤ t → |β t| ≤ B) (x : AgentState) {c : ℝ → ℝ} (hc : Measurable c) {C : ℝ}
    (hcb : ∀ t, 0 ≤ t → |c t| ≤ C) :
    IntegrableOn (fun t => Real.exp (-(m.discount * t)) * (c t * μ t x)) (Ioi 0) := by
  refine integrableOn_disc m.discount_pos (C := C * ∑ y, ρ 0 y) ?_ ?_
  · exact (hc.mul (h.measurable x)).aestronglyMeasurable
  · intro t ht
    rw [abs_mul, abs_of_nonneg (h.activity_nonneg t ht x)]
    exact mul_le_mul (hcb t ht) ((h.activity_le t ht x).trans (h.le_sum hβ hβb ht x))
      (h.activity_nonneg t ht x) ((abs_nonneg _).trans (hcb t ht))

end IsStateActivityLaw

namespace IsStateActivityLaw

variable {m : AgentParams} {β : ℝ → ℝ} {ρ μ : ℝ → AgentState → ℝ}

private theorem tendsto_rho (h : IsStateActivityLaw m β ρ μ) (hβ : Measurable β) {B : ℝ}
    (hβb : ∀ t, 0 ≤ t → |β t| ≤ B) (x : AgentState) :
    Tendsto (fun t => Real.exp (-(m.discount * t)) * ρ t x) atTop (𝓝 0) :=
  tendsto_disc_zero m.discount_pos (C := ∑ y, ρ 0 y) fun t ht => by
    rw [abs_of_nonneg (h.nonneg ht x)]; exact h.le_sum hβ hβb ht x

private theorem integrableOn_rho (h : IsStateActivityLaw m β ρ μ) (hβ : Measurable β) {B : ℝ}
    (hβb : ∀ t, 0 ≤ t → |β t| ≤ B) (x : AgentState) :
    IntegrableOn (fun t => Real.exp (-(m.discount * t)) * ρ t x) (Ioi 0) := by
  refine (h.integrableOn_disc_rho hβ hβb x (c := fun _ => 1) measurable_const (C := 1)
    (fun _ _ => by simp)).congr_fun (fun t _ => by simp) measurableSet_Ioi

private theorem integrableOn_flux (h : IsStateActivityLaw m β ρ μ) (hβ : Measurable β) {B : ℝ}
    (hβb : ∀ t, 0 ≤ t → |β t| ≤ B) :
    IntegrableOn (fun t => Real.exp (-(m.discount * t)) * (β t * μ t .s)) (Ioi 0) :=
  h.integrableOn_disc_mu hβ hβb .s hβ hβb

-- For `β` measurable and bounded on `[0, ∞)`: the discounted (Laplace) form of the susceptible
-- equation.
private theorem disc_s (h : IsStateActivityLaw m β ρ μ) (hβ : Measurable β) {B : ℝ}
    (hβb : ∀ t, 0 ≤ t → |β t| ≤ B) :
    m.discount * disc m.discount (fun t => ρ t .s) =
      ρ 0 .s - m.rateSA * disc m.discount (fun t => β t * μ t .s) := by
  have := disc_eq_of_integral (γ := m.discount) (C := ρ 0 .s)
    (g := fun τ => (-m.rateSA) * (β τ * μ τ .s)) (h := fun t => ρ t .s)
    (fun t ht => ((h.intervalIntegrable_flux hβ hβb ht).neg).congr (fun τ _ => by
      simp only [Pi.neg_apply]; ring))
    (IntegrableOn.congr_fun ((h.integrableOn_flux hβ hβb).const_mul (-m.rateSA))
      (fun t _ => by ring) measurableSet_Ioi)
    (h.integrableOn_rho hβ hβb .s)
    (fun t ht => by
      rw [h.s_eq t ht, sub_eq_add_neg, ← intervalIntegral.integral_neg]
      congr 1; congr 1; ext τ; ring)
    (h.tendsto_rho hβ hβb .s)
  rw [this, disc_const_mul]
  ring

-- For `β` measurable and bounded on `[0, ∞)`: the discounted (Laplace) form of the presymptomatic
-- equation.
private theorem disc_a (h : IsStateActivityLaw m β ρ μ) (hβ : Measurable β) {B : ℝ}
    (hβb : ∀ t, 0 ≤ t → |β t| ≤ B) :
    m.discount * disc m.discount (fun t => ρ t .a) =
      ρ 0 .a + m.rateSA * disc m.discount (fun t => β t * μ t .s) -
        m.rateAI * disc m.discount (fun t => ρ t .a) := by
  have hi1 : IntegrableOn (fun t => m.rateSA * (Real.exp (-(m.discount * t)) * (β t * μ t .s)))
      (Ioi 0) := (h.integrableOn_flux hβ hβb).const_mul m.rateSA
  have hi2 : IntegrableOn (fun t => m.rateAI * (Real.exp (-(m.discount * t)) * ρ t .a)) (Ioi 0) :=
    (h.integrableOn_rho hβ hβb .a).const_mul m.rateAI
  have := disc_eq_of_integral (γ := m.discount) (C := ρ 0 .a)
    (g := fun τ => m.rateSA * β τ * μ τ .s - m.rateAI * ρ τ .a) (h := fun t => ρ t .a)
    (fun t ht => (h.intervalIntegrable_flux hβ hβb ht).sub (h.intervalIntegrable_rho .a ht _))
    (IntegrableOn.congr_fun (hi1.sub hi2) (fun t _ => by simp only [Pi.sub_apply]; ring)
      measurableSet_Ioi)
    (h.integrableOn_rho hβ hβb .a) (fun t ht => h.a_eq t ht) (h.tendsto_rho hβ hβb .a)
  have hg : disc m.discount (fun τ => m.rateSA * β τ * μ τ .s - m.rateAI * ρ τ .a) =
      m.rateSA * disc m.discount (fun t => β t * μ t .s) -
        m.rateAI * disc m.discount (fun t => ρ t .a) := by
    simp only [disc]
    rw [← integral_const_mul, ← integral_const_mul, ← integral_sub hi1 hi2]
    congr 1; ext t; ring
  rw [this, hg]
  ring

-- For `β` measurable and bounded on `[0, ∞)`: the discounted (Laplace) form of the symptomatic
-- equation.
private theorem disc_i (h : IsStateActivityLaw m β ρ μ) (hβ : Measurable β) {B : ℝ}
    (hβb : ∀ t, 0 ≤ t → |β t| ≤ B) :
    m.discount * disc m.discount (fun t => ρ t .i) =
      ρ 0 .i + m.rateAI * disc m.discount (fun t => ρ t .a) -
        (m.rateIR + m.rateID) * disc m.discount (fun t => ρ t .i) := by
  have hi1 : IntegrableOn (fun t => m.rateAI * (Real.exp (-(m.discount * t)) * ρ t .a)) (Ioi 0) :=
    (h.integrableOn_rho hβ hβb .a).const_mul m.rateAI
  have hi2 : IntegrableOn
      (fun t => (m.rateIR + m.rateID) * (Real.exp (-(m.discount * t)) * ρ t .i)) (Ioi 0) :=
    (h.integrableOn_rho hβ hβb .i).const_mul (m.rateIR + m.rateID)
  have := disc_eq_of_integral (γ := m.discount) (C := ρ 0 .i)
    (g := fun τ => m.rateAI * ρ τ .a - (m.rateIR + m.rateID) * ρ τ .i) (h := fun t => ρ t .i)
    (fun t ht => (h.intervalIntegrable_rho .a ht _).sub (h.intervalIntegrable_rho .i ht _))
    (IntegrableOn.congr_fun (hi1.sub hi2) (fun t _ => by simp only [Pi.sub_apply]; ring)
      measurableSet_Ioi)
    (h.integrableOn_rho hβ hβb .i) (fun t ht => h.i_eq t ht) (h.tendsto_rho hβ hβb .i)
  have hg : disc m.discount (fun τ => m.rateAI * ρ τ .a - (m.rateIR + m.rateID) * ρ τ .i) =
      m.rateAI * disc m.discount (fun t => ρ t .a) -
        (m.rateIR + m.rateID) * disc m.discount (fun t => ρ t .i) := by
    simp only [disc]
    rw [← integral_const_mul, ← integral_const_mul, ← integral_sub hi1 hi2]
    congr 1; ext t; ring
  rw [this, hg]
  ring

-- For `β` and `α` measurable and bounded on `[0, ∞)`: the cost identity.
private theorem cost_eq (h : IsStateActivityLaw m β ρ μ) (hβ : Measurable β) {B : ℝ}
    (hβb : ∀ t, 0 ≤ t → |β t| ≤ B) {α : ℝ → ℝ} (hα : Measurable α) {A : ℝ}
    (hαb : ∀ t, 0 ≤ t → |α t| ≤ A) :
    cost m α ρ μ =
      disc m.discount (fun t => (m.rateSA * phiBarA m * β t - α t) * μ t .s) +
        disc m.discount (fun t => (1 - α t) * (μ t .a + μ t .i)) +
        (phiBarA m * ρ 0 .a + phiBarI m * ρ 0 .i + ρ 0 .r * m.terminalCost .r +
          ρ 0 .d * m.terminalCost .d) := by
  have i1 : IntegrableOn (fun t => Real.exp (-(m.discount * t)) *
      ((m.rateSA * phiBarA m * β t - α t) * μ t .s)) (Ioi 0) :=
    h.integrableOn_disc_mu hβ hβb .s ((measurable_const.mul hβ).sub hα)
      (C := |m.rateSA * phiBarA m| * B + A) fun t ht => by
        refine (abs_sub _ _).trans (add_le_add ?_ (hαb t ht))
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hβb t ht) (abs_nonneg _)
  have i2a := h.integrableOn_disc_mu hβ hβb .a (c := fun t => 1 - α t) (measurable_const.sub hα)
    (C := 1 + A) fun t ht => (abs_sub _ _).trans (add_le_add (by simp) (hαb t ht))
  have i2i := h.integrableOn_disc_mu hβ hβb .i (c := fun t => 1 - α t) (measurable_const.sub hα)
    (C := 1 + A) fun t ht => (abs_sub _ _).trans (add_le_add (by simp) (hαb t ht))
  have i2 : IntegrableOn (fun t => Real.exp (-(m.discount * t)) *
      ((1 - α t) * (μ t .a + μ t .i))) (Ioi 0) :=
    IntegrableOn.congr_fun (i2a.add i2i) (fun t _ => by simp only [Pi.add_apply]; ring)
      measurableSet_Ioi
  have i3 := integrableOn_disc_const_mul
    (1 + (m.rateIR * m.terminalCost .r + m.rateID * m.terminalCost .d))
    (h.integrableOn_rho hβ hβb .i)
  have i4 := integrableOn_disc_const_mul (m.rateSA * phiBarA m) (h.integrableOn_flux hβ hβb)
  have hint : (∫ t in Ioi 0, Real.exp (-(m.discount * t)) *
      ((∑ x ∈ ({.s, .a, .i} : Finset AgentState),
          (healthCost x * ρ t x + (altruisticCost x - α t) * μ t x)) +
        (m.rateIR * m.terminalCost .r + m.rateID * m.terminalCost .d) * ρ t .i)) =
      disc m.discount (fun t => (m.rateSA * phiBarA m * β t - α t) * μ t .s +
          (1 - α t) * (μ t .a + μ t .i) +
          (1 + (m.rateIR * m.terminalCost .r + m.rateID * m.terminalCost .d)) * ρ t .i -
          m.rateSA * phiBarA m * (β t * μ t .s)) := by
    unfold disc
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq,
      not_false_eq_true, or_self, Finset.sum_singleton, healthCost, altruisticCost]
    ring
  rw [disc_sub (integrableOn_disc_add (integrableOn_disc_add i1 i2) i3) i4,
    disc_add (integrableOn_disc_add i1 i2) i3, disc_add i1 i2, disc_const_mul,
    disc_const_mul] at hint
  have Ha := h.disc_a hβ hβb
  have Hi := h.disc_i hβ hβb
  have hd0 := m.discount_pos
  have hIR := m.rateIR_nonneg
  have hID := m.rateID_nonneg
  have hAI := m.rateAI_nonneg
  have e1 : phiBarI m * (m.discount + (m.rateIR + m.rateID)) =
      1 + (m.rateIR * m.terminalCost .r + m.rateID * m.terminalCost .d) := by
    have : m.discount + m.rateIR + m.rateID ≠ 0 := by positivity
    unfold phiBarI healthCost
    field_simp
    ring
  have e2 : phiBarA m * (m.discount + m.rateAI) = m.rateAI * phiBarI m := by
    have : m.discount + m.rateAI ≠ 0 := by positivity
    unfold phiBarA
    field_simp
  unfold cost
  rw [hint]
  linear_combination (-(disc m.discount fun t => ρ t .i)) * e1 + phiBarI m * Hi -
    (disc m.discount fun t => ρ t .a) * e2 + phiBarA m * Ha

end IsStateActivityLaw

/-! ### Feedback laws, optimality and stationary laws -/

-- A feedback law: an activity `u t x ∈ [0, 1]` in each state, measurable in time.
structure IsFeedbackLaw (u : ℝ → AgentState → ℝ) : Prop where
  /-- The activity in each state is measurable in time. -/
  measurable : ∀ x, Measurable fun t => u t x
  /-- The activity is nonnegative. -/
  nonneg : ∀ t x, 0 ≤ u t x
  /-- The activity is at most `1`. -/
  le_one : ∀ t x, u t x ≤ 1

-- The stationary feedback law with activity `c` for a susceptible and isolation otherwise.
def isolatingLaw (c : ℝ) : ℝ → AgentState → ℝ := fun _ x => if x = .s then c else 0

-- The costs of the state–activity laws from the initial weights `p₀`.
def costs (m : AgentParams) (β α : ℝ → ℝ) (p₀ : AgentState → ℝ) : Set ℝ :=
  {J | ∃ ρ μ, IsStateActivityLaw m β ρ μ ∧ ρ 0 = p₀ ∧ J = cost m α ρ μ}

/-- **Optimal feedback law and value in the presymptomatic-spread epidemic mean-field game.**
For agent parameters `m`, mean-field processes `β` and `α`, initial weights `p₀` and a real `v`,
the feedback law `u` is optimal from `p₀` with value `v` when `u` is measurable in time with
values in `[0, 1]`, `u` has a state–activity law from `p₀` (state weights `ρ` with `ρ 0 = p₀`
forming a state–activity law with the activity weights `μ_t(x) = u(t, x) ρ_t(x)`), every such
law has cost `v`, and `v` is the least cost of the state–activity laws from `p₀`.

Source: Olmez et al., arXiv:2111.10422v1, Section II.C (the best response
`Ψ(β, α) = arg min_U J(U; β, α)` over feedback laws, Remark 2) and Section III.A (the value
function (3)). -/
def IsOptimalFrom (m : AgentParams) (β α : ℝ → ℝ) (u : ℝ → AgentState → ℝ) (p₀ : AgentState → ℝ)
    (v : ℝ) : Prop :=
  IsFeedbackLaw u ∧
    (∃ ρ, IsStateActivityLaw m β ρ (fun t x => u t x * ρ t x) ∧ ρ 0 = p₀) ∧
    (∀ ρ, IsStateActivityLaw m β ρ (fun t x => u t x * ρ t x) → ρ 0 = p₀ →
      cost m α ρ (fun t x => u t x * ρ t x) = v) ∧
    IsLeast (costs m β α p₀) v

-- The generator of the agent's chain when a susceptible's infection activity is `b`.
def generator (m : AgentParams) (b : ℝ) : Matrix AgentState AgentState ℝ := fun x y =>
  match x, y with
  | .s, .s => -(m.rateSA * b)
  | .s, .a => m.rateSA * b
  | .a, .a => -m.rateAI
  | .a, .i => m.rateAI
  | .i, .i => -(m.rateIR + m.rateID)
  | .i, .r => m.rateIR
  | .i, .d => m.rateID
  | _, _ => 0

-- The generator is a rate matrix for `b ≥ 0`.
theorem isRateMatrix_generator (m : AgentParams) {b : ℝ} (hb : 0 ≤ b) :
    IsRateMatrix (generator m b) where
  nonneg_of_ne := by
    intro x y hxy
    have := m.rateSA_nonneg; have := m.rateAI_nonneg; have := m.rateIR_nonneg
    have := m.rateID_nonneg
    cases x <;> cases y <;> first | exact absurd rfl hxy | (simp only [generator]; positivity)
  sum_row := by
    intro x
    cases x <;> simp [sum_agentState, generator]

open scoped Matrix.Norms.Elementwise in
private theorem hasDerivAt_vecMul_ctmcTransition (Q : Matrix AgentState AgentState ℝ)
    (p₀ : AgentState → ℝ) (x : AgentState) (t : ℝ) :
    HasDerivAt (fun t => (p₀ ᵥ* ctmcTransition Q t) x)
      (((p₀ ᵥ* ctmcTransition Q t) ᵥ* Q) x) t := by
  have hP : ∀ y, HasDerivAt (fun t => ctmcTransition Q t y x)
      ((ctmcTransition Q t * Q) y x) t := by
    intro y
    let coord : Matrix AgentState AgentState ℝ →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : AgentState => ℝ) x).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : AgentState => AgentState → ℝ) y)
    exact coord.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_ctmcTransition_forward Q t)
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun y _ => (hP y).const_mul (p₀ y))
  rw [Matrix.vecMul_vecMul]
  simpa only [Matrix.vecMul, dotProduct] using hsum

-- For `β ≥ 0` and `c ∈ [0, 1]`, the stationary feedback law `isolatingLaw c` under the constant
-- mean field `β` has a state–activity law from any nonnegative initial weights: the weights
-- `p₀ ᵥ* exp (t Q)` of the chain.
theorem exists_law_isolatingLaw (m : AgentParams) {β c : ℝ} (hβ : 0 ≤ β) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    {p₀ : AgentState → ℝ} (hp₀ : ∀ x, 0 ≤ p₀ x) :
    ∃ ρ, IsStateActivityLaw m (fun _ => β) ρ (fun t x => isolatingLaw c t x * ρ t x) ∧
      ρ 0 = p₀ ∧ ∀ x, Continuous fun t => ρ t x := by
  set Q := generator m (β * c) with hQdef
  have hQ := isRateMatrix_generator m (mul_nonneg hβ hc0)
  set ρ : ℝ → AgentState → ℝ := fun t => p₀ ᵥ* ctmcTransition Q t with hρ
  have hd : ∀ x t, HasDerivAt (fun t => ρ t x) ((ρ t ᵥ* Q) x) t :=
    fun x t => hasDerivAt_vecMul_ctmcTransition Q p₀ x t
  have hcont : ∀ x, Continuous fun t => ρ t x :=
    fun x => continuous_iff_continuousAt.2 fun t => (hd x t).continuousAt
  have hcontd : ∀ x, Continuous fun t => (ρ t ᵥ* Q) x := by
    intro x
    simp only [Matrix.vecMul, dotProduct]
    have := hcont
    fun_prop
  have hftc : ∀ x t, ρ t x = ρ 0 x + ∫ τ in (0 : ℝ)..t, (ρ τ ᵥ* Q) x := by
    intro x t
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ => hd x τ)
      ((hcontd x).intervalIntegrable 0 t)]
    ring
  have hnn : ∀ t, 0 ≤ t → ∀ x, 0 ≤ ρ t x := by
    intro t ht x
    simp only [hρ, Matrix.vecMul, dotProduct]
    exact Finset.sum_nonneg fun y _ => mul_nonneg (hp₀ y) (hQ.ctmcTransition_nonneg ht y x)
  have hu : ∀ t x, 0 ≤ isolatingLaw c t x ∧ isolatingLaw c t x ≤ 1 := by
    intro t x
    unfold isolatingLaw
    split_ifs
    · exact ⟨hc0, hc1⟩
    · exact ⟨le_rfl, zero_le_one⟩
  have hgen : ∀ t, (ρ t ᵥ* Q) .s = -(m.rateSA * β * (c * ρ t .s)) ∧
      (ρ t ᵥ* Q) .a = m.rateSA * β * (c * ρ t .s) - m.rateAI * ρ t .a ∧
      (ρ t ᵥ* Q) .i = m.rateAI * ρ t .a - (m.rateIR + m.rateID) * ρ t .i ∧
      (ρ t ᵥ* Q) .r = m.rateIR * ρ t .i ∧ (ρ t ᵥ* Q) .d = m.rateID * ρ t .i := by
    intro t
    simp only [Matrix.vecMul, dotProduct, sum_agentState, hQdef, generator]
    refine ⟨by ring, by ring, by ring, by ring, by ring⟩
  refine ⟨ρ, ⟨fun x => (hcont x).continuousOn, fun x => measurable_const.mul (hcont x).measurable,
    fun t ht x => mul_nonneg (hu t x).1 (hnn t ht x),
    fun t ht x => mul_le_of_le_one_left (hnn t ht x) (hu t x).2, ?_, ?_, ?_, ?_, ?_⟩, ?_, hcont⟩
  · intro t _
    rw [hftc .s t, sub_eq_add_neg, ← intervalIntegral.integral_neg]
    congr 1
    refine intervalIntegral.integral_congr fun τ _ => ?_
    simp only [(hgen τ).1, isolatingLaw, ↓reduceIte]
  · intro t _
    rw [hftc .a t]
    congr 1
    refine intervalIntegral.integral_congr fun τ _ => ?_
    simp only [(hgen τ).2.1, isolatingLaw, ↓reduceIte]
  · intro t _
    rw [hftc .i t]
    congr 1
    exact intervalIntegral.integral_congr fun τ _ => (hgen τ).2.2.1
  · intro t _
    rw [hftc .r t]
    congr 1
    exact intervalIntegral.integral_congr fun τ _ => (hgen τ).2.2.2.1
  · intro t _
    rw [hftc .d t]
    congr 1
    exact intervalIntegral.integral_congr fun τ _ => (hgen τ).2.2.2.2
  · simp [hρ, ctmcTransition_zero]

/-! ### The agent's problem under a constant mean field -/

private theorem disc_congr {γ : ℝ} {f g : ℝ → ℝ} (hfg : ∀ t, 0 ≤ t → f t = g t) :
    disc γ f = disc γ g := by
  unfold disc
  exact setIntegral_congr_fun measurableSet_Ioi fun t ht => by rw [hfg t (le_of_lt ht)]

private theorem disc_eq_zero_of_ae {γ : ℝ} {f : ℝ → ℝ}
    (hf : ∀ᵐ t ∂volume.restrict (Ioi 0), f t = 0) : disc γ f = 0 := by
  unfold disc
  exact integral_eq_zero_of_ae (by filter_upwards [hf] with t ht; simp [ht])

-- For `β` measurable and bounded on `[0, ∞)`: if the discounted activity of the infected states
-- vanishes, they are inactive almost everywhere.
private theorem IsStateActivityLaw.ae_isolated {m : AgentParams} {β : ℝ → ℝ}
    {ρ μ : ℝ → AgentState → ℝ} (h : IsStateActivityLaw m β ρ μ) (hβ : Measurable β) {B : ℝ}
    (hβb : ∀ t, 0 ≤ t → |β t| ≤ B) (hz : disc m.discount (fun t => μ t .a + μ t .i) = 0) :
    ∀ᵐ t ∂volume.restrict (Ioi 0), μ t .a = 0 ∧ μ t .i = 0 := by
  have hint : ∀ x, IntegrableOn (fun t => Real.exp (-(m.discount * t)) * μ t x) (Ioi 0) :=
    fun x => (h.integrableOn_disc_mu hβ hβb x (c := fun _ => 1) measurable_const (C := 1)
      (fun _ _ => by simp)).congr_fun (fun t _ => by simp) measurableSet_Ioi
  have hae := ae_eq_zero_of_disc_eq_zero
    (fun t ht => add_nonneg (h.activity_nonneg t ht _) (h.activity_nonneg t ht _))
    (integrableOn_disc_add (hint .a) (hint .i)) hz
  filter_upwards [hae, ae_restrict_mem measurableSet_Ioi] with t ht ht0
  have h1 := h.activity_nonneg t (le_of_lt ht0) .a
  have h2 := h.activity_nonneg t (le_of_lt ht0) .i
  constructor <;> linarith

theorem isFeedbackLaw_isolatingLaw {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    IsFeedbackLaw (isolatingLaw c) where
  measurable _ := measurable_const
  nonneg t x := by unfold isolatingLaw; split_ifs <;> linarith
  le_one t x := by unfold isolatingLaw; split_ifs <;> linarith

namespace IsStateActivityLaw

variable {m : AgentParams} {ρ μ : ℝ → AgentState → ℝ}

private theorem integrableOn_mu {β : ℝ → ℝ} (h : IsStateActivityLaw m β ρ μ) (hβ : Measurable β)
    {B : ℝ} (hβb : ∀ t, 0 ≤ t → |β t| ≤ B) (x : AgentState) :
    IntegrableOn (fun t => Real.exp (-(m.discount * t)) * μ t x) (Ioi 0) :=
  (h.integrableOn_disc_mu hβ hβb x (c := fun _ => 1) measurable_const (C := 1)
    (fun _ _ => by simp)).congr_fun (fun t _ => by simp) measurableSet_Ioi

-- With no initial susceptible weight and a constant mean field `β ≥ 0`, the susceptible weight
-- and activity vanish for `t ≥ 0`.
private theorem s_eq_zero {β : ℝ} (hβ : 0 ≤ β) (h : IsStateActivityLaw m (fun _ => β) ρ μ)
    (h0 : ρ 0 .s = 0) {t : ℝ} (ht : 0 ≤ t) : ρ t .s = 0 ∧ μ t .s = 0 := by
  have h1 := h.s_eq t ht
  have hint : 0 ≤ ∫ τ in (0 : ℝ)..t, m.rateSA * β * μ τ .s :=
    intervalIntegral.integral_nonneg ht fun τ hτ =>
      mul_nonneg (mul_nonneg m.rateSA_nonneg hβ) (h.activity_nonneg τ hτ.1 _)
  have h2 := h.nonneg ht .s
  have hρ : ρ t .s = 0 := by rw [h0] at h1; linarith
  refine ⟨hρ, le_antisymm ?_ (h.activity_nonneg t ht _)⟩
  rw [← hρ]
  exact h.activity_le t ht _

-- The cost under a constant mean field `(β, α)`.
private theorem cost_eq_const {β α : ℝ} (h : IsStateActivityLaw m (fun _ => β) ρ μ) :
    cost m (fun _ => α) ρ μ =
      (m.rateSA * β * phiBarA m - α) * disc m.discount (fun t => μ t .s) +
        (1 - α) * disc m.discount (fun t => μ t .a + μ t .i) +
        (phiBarA m * ρ 0 .a + phiBarI m * ρ 0 .i + ρ 0 .r * m.terminalCost .r +
          ρ 0 .d * m.terminalCost .d) := by
  rw [h.cost_eq measurable_const (B := |β|) (fun _ _ => le_rfl) measurable_const (A := |α|)
    (fun _ _ => le_rfl), ← disc_const_mul, ← disc_const_mul]
  congr 2
  exact disc_congr fun t _ => by ring

-- Under a constant mean field `β`: `(γ + λ^{SA} β) L[μ(s)] ≤ ρ₀(s)`.
private theorem disc_mu_s_le {β : ℝ} (h : IsStateActivityLaw m (fun _ => β) ρ μ) :
    (m.discount + m.rateSA * β) * disc m.discount (fun t => μ t .s) ≤ ρ 0 .s := by
  have hs := h.disc_s measurable_const (B := |β|) (fun _ _ => le_rfl)
  rw [disc_const_mul] at hs
  have hle : disc m.discount (fun t => μ t .s) ≤ disc m.discount (fun t => ρ t .s) :=
    disc_mono (h.integrableOn_mu measurable_const (B := |β|) (fun _ _ => le_rfl) .s)
      (h.integrableOn_rho measurable_const (B := |β|) (fun _ _ => le_rfl) .s)
      fun t ht => h.activity_le t ht _
  have := mul_le_mul_of_nonneg_left hle m.discount_pos.le
  nlinarith

end IsStateActivityLaw

open IsStateActivityLaw in
-- Packaging of optimality.
private theorem isOptimalFrom_of {m : AgentParams} {β α : ℝ → ℝ} {u : ℝ → AgentState → ℝ}
    {p₀ : AgentState → ℝ} {v : ℝ} (hu : IsFeedbackLaw u)
    (hex : ∃ ρ, IsStateActivityLaw m β ρ (fun t x => u t x * ρ t x) ∧ ρ 0 = p₀)
    (hval : ∀ ρ, IsStateActivityLaw m β ρ (fun t x => u t x * ρ t x) → ρ 0 = p₀ →
      cost m α ρ (fun t x => u t x * ρ t x) = v)
    (hlow : ∀ ρ μ, IsStateActivityLaw m β ρ μ → ρ 0 = p₀ → v ≤ cost m α ρ μ) :
    IsOptimalFrom m β α u p₀ v := by
  refine ⟨hu, hex, hval, ?_, ?_⟩
  · obtain ⟨ρ, hρ, h0⟩ := hex
    exact ⟨ρ, _, hρ, h0, (hval ρ hρ h0).symm⟩
  · rintro J ⟨ρ, μ, hρ, h0, rfl⟩
    exact hlow ρ μ hρ h0

-- From any nonnegative initial law `p₀` with no susceptible weight, under a constant mean field
-- `β ≥ 0`, `α ≤ 1`: isolation is optimal, with value
-- `φ̄(a) p₀(a) + φ̄(i) p₀(i) + φ(r) p₀(r) + φ(d) p₀(d)`, and every optimal law isolates almost
-- everywhere when `α < 1`.
private theorem infected_isolate (m : AgentParams) {β α : ℝ} (hβ : 0 ≤ β) (hα : α ≤ 1)
    (p₀ : AgentState → ℝ) (hp₀ : ∀ x, 0 ≤ p₀ x) (hs : p₀ .s = 0) :
    IsOptimalFrom m (fun _ => β) (fun _ => α) (isolatingLaw 0) p₀
        (phiBarA m * p₀ .a + phiBarI m * p₀ .i + p₀ .r * m.terminalCost .r +
          p₀ .d * m.terminalCost .d) ∧
      (α < 1 → ∀ ρ μ, IsStateActivityLaw m (fun _ => β) ρ μ → ρ 0 = p₀ →
        cost m (fun _ => α) ρ μ = phiBarA m * p₀ .a + phiBarI m * p₀ .i +
          p₀ .r * m.terminalCost .r + p₀ .d * m.terminalCost .d →
        ∀ᵐ t ∂volume.restrict (Ioi 0), μ t .a = 0 ∧ μ t .i = 0) := by
  have key : ∀ ρ μ, IsStateActivityLaw m (fun _ => β) ρ μ → ρ 0 = p₀ →
      cost m (fun _ => α) ρ μ = (1 - α) * disc m.discount (fun t => μ t .a + μ t .i) +
        (phiBarA m * p₀ .a + phiBarI m * p₀ .i + p₀ .r * m.terminalCost .r +
          p₀ .d * m.terminalCost .d) := by
    intro ρ μ h h0
    rw [h.cost_eq_const, disc_eq_zero_of_ae (f := fun t => μ t .s)
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht =>
        (h.s_eq_zero hβ (by rw [h0, hs]) (le_of_lt ht)).2), h0]
    ring
  have hY : ∀ ρ μ, IsStateActivityLaw m (fun _ => β) ρ μ →
      0 ≤ disc m.discount (fun t => μ t .a + μ t .i) := fun ρ μ h =>
    disc_nonneg fun t ht => add_nonneg (h.activity_nonneg t ht _) (h.activity_nonneg t ht _)
  refine ⟨isOptimalFrom_of (isFeedbackLaw_isolatingLaw le_rfl zero_le_one) ?_ ?_ ?_, ?_⟩
  · obtain ⟨ρ, h, h0, -⟩ := exists_law_isolatingLaw m hβ le_rfl zero_le_one hp₀
    exact ⟨ρ, h, h0⟩
  · intro ρ h h0
    rw [key ρ _ h h0, disc_eq_zero_of_ae (Eventually.of_forall fun t => by simp [isolatingLaw])]
    ring
  · intro ρ μ h h0
    rw [key ρ μ h h0]
    nlinarith [hY ρ μ h]
  · intro hα1 ρ μ h h0 hc
    rw [key ρ μ h h0] at hc
    have hz : disc m.discount (fun t => μ t .a + μ t .i) = 0 := by
      have : (1 - α) * disc m.discount (fun t => μ t .a + μ t .i) = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left (by linarith)
    exact h.ae_isolated measurable_const (B := |β|) (fun _ _ => le_rfl) hz

-- From the susceptible state under a constant mean field `β ≥ 0`, `α ≤ 1`: the threshold.
private theorem susceptible_threshold (m : AgentParams) {β α : ℝ} (hβ : 0 ≤ β) (hα : α ≤ 1) :
    (m.rateSA * β * phiBarA m < α →
      IsOptimalFrom m (fun _ => β) (fun _ => α) (isolatingLaw 1) (Pi.single .s 1)
          ((m.rateSA * β * phiBarA m - α) / (m.rateSA * β + m.discount)) ∧
        (α < 1 → ∀ ρ μ, IsStateActivityLaw m (fun _ => β) ρ μ → ρ 0 = Pi.single .s 1 →
          cost m (fun _ => α) ρ μ =
            (m.rateSA * β * phiBarA m - α) / (m.rateSA * β + m.discount) →
          ∀ᵐ t ∂volume.restrict (Ioi 0), μ t .s = ρ t .s ∧ μ t .a = 0 ∧ μ t .i = 0)) ∧
    (α ≤ m.rateSA * β * phiBarA m →
      IsOptimalFrom m (fun _ => β) (fun _ => α) (isolatingLaw 0) (Pi.single .s 1) 0 ∧
        (α < 1 → ∀ ρ μ, IsStateActivityLaw m (fun _ => β) ρ μ → ρ 0 = Pi.single .s 1 →
          cost m (fun _ => α) ρ μ = 0 →
          ∀ᵐ t ∂volume.restrict (Ioi 0), μ t .a = 0 ∧ μ t .i = 0 ∧
            (α < m.rateSA * β * phiBarA m → μ t .s = 0)) ∧
        (α = m.rateSA * β * phiBarA m → ∀ ρ μ, IsStateActivityLaw m (fun _ => β) ρ μ →
          ρ 0 = Pi.single .s 1 → (∀ᵐ t ∂volume.restrict (Ioi 0), μ t .a = 0 ∧ μ t .i = 0) →
          cost m (fun _ => α) ρ μ = 0)) := by
  set κ := m.rateSA * β * phiBarA m with hκ
  set G := m.rateSA * β + m.discount with hG
  have hG0 : 0 < G := by have := m.rateSA_nonneg; have := m.discount_pos; positivity
  have hB : ∀ t : ℝ, 0 ≤ t → |(fun _ => β) t| ≤ |β| := fun _ _ => le_rfl
  -- the decomposition of the cost from `s`
  have key : ∀ ρ μ, IsStateActivityLaw m (fun _ => β) ρ μ → ρ 0 = Pi.single .s 1 →
      cost m (fun _ => α) ρ μ = (κ - α) * disc m.discount (fun t => μ t .s) +
        (1 - α) * disc m.discount (fun t => μ t .a + μ t .i) := by
    intro ρ μ h h0
    rw [h.cost_eq_const, h0]
    simp [hκ]
  have hX : ∀ ρ μ, IsStateActivityLaw m (fun _ => β) ρ μ → ρ 0 = Pi.single .s 1 →
      G * disc m.discount (fun t => μ t .s) ≤ 1 := by
    intro ρ μ h h0
    have := h.disc_mu_s_le
    rw [h0] at this
    simpa [hG, add_comm] using this
  have hX0 : ∀ ρ μ, IsStateActivityLaw m (fun _ => β) ρ μ →
      0 ≤ disc m.discount (fun t => μ t .s) := fun ρ μ h =>
    disc_nonneg fun t ht => h.activity_nonneg t ht _
  have hY : ∀ ρ μ, IsStateActivityLaw m (fun _ => β) ρ μ →
      0 ≤ disc m.discount (fun t => μ t .a + μ t .i) := fun ρ μ h =>
    disc_nonneg fun t ht => add_nonneg (h.activity_nonneg t ht _) (h.activity_nonneg t ht _)
  have hYae : ∀ ρ μ, IsStateActivityLaw m (fun _ => β) ρ μ →
      disc m.discount (fun t => μ t .a + μ t .i) = 0 →
      ∀ᵐ t ∂volume.restrict (Ioi 0), μ t .a = 0 ∧ μ t .i = 0 := by
    intro ρ μ h hz
    exact h.ae_isolated measurable_const hB hz
  refine ⟨fun hlt => ⟨isOptimalFrom_of (isFeedbackLaw_isolatingLaw zero_le_one le_rfl) ?_ ?_ ?_,
    ?_⟩, fun hle => ⟨isOptimalFrom_of (isFeedbackLaw_isolatingLaw le_rfl zero_le_one) ?_ ?_ ?_,
    ?_, ?_⟩⟩
  · obtain ⟨ρ, h, h0, -⟩ := exists_law_isolatingLaw m hβ zero_le_one le_rfl
      (p₀ := Pi.single .s 1) fun x => by by_cases hx : x = .s <;> simp [hx]
    exact ⟨ρ, h, h0⟩
  · intro ρ h h0
    have hs := h.disc_s measurable_const hB
    have e1 : disc m.discount (fun t => (fun _ => β) t * (isolatingLaw 1 t .s * ρ t .s)) =
        β * disc m.discount (fun t => ρ t .s) := by
      rw [← disc_const_mul]; exact disc_congr fun t _ => by simp [isolatingLaw]
    have e2 : disc m.discount (fun t => isolatingLaw 1 t .s * ρ t .s) =
        disc m.discount (fun t => ρ t .s) := disc_congr fun t _ => by simp [isolatingLaw]
    have e3 : disc m.discount
        (fun t => isolatingLaw 1 t .a * ρ t .a + isolatingLaw 1 t .i * ρ t .i) = 0 :=
      disc_eq_zero_of_ae (Eventually.of_forall fun t => by simp [isolatingLaw])
    rw [e1, h0] at hs
    simp only [Pi.single_eq_same] at hs
    rw [key ρ _ h h0, e2, e3]
    have hD : disc m.discount (fun t => ρ t .s) = 1 / G := by
      rw [eq_div_iff hG0.ne']; rw [hG]; linarith
    rw [hD]
    field_simp
    ring
  · intro ρ μ h h0
    rw [key ρ μ h h0]
    have h1 := hX ρ μ h h0
    have h2 := hY ρ μ h
    have h3 : (κ - α) / G ≤ (κ - α) * disc m.discount (fun t => μ t .s) := by
      rw [div_le_iff₀ hG0]
      nlinarith
    nlinarith
  · intro hα1 ρ μ h h0 hc
    rw [key ρ μ h h0] at hc
    have h1 := hX ρ μ h h0
    have h2 := hY ρ μ h
    have h3 : (κ - α) / G ≤ (κ - α) * disc m.discount (fun t => μ t .s) := by
      rw [div_le_iff₀ hG0]
      nlinarith
    have hYz : disc m.discount (fun t => μ t .a + μ t .i) = 0 := by
      have : (1 - α) * disc m.discount (fun t => μ t .a + μ t .i) ≤ 0 := by linarith
      nlinarith
    have hXv : G * disc m.discount (fun t => μ t .s) = 1 := by
      have : (κ - α) * disc m.discount (fun t => μ t .s) = (κ - α) / G := by
        rw [hYz, mul_zero, add_zero] at hc; exact hc
      rw [eq_div_iff hG0.ne'] at this
      have hne : κ - α ≠ 0 := by linarith
      have := mul_left_cancel₀ hne
        (by linarith : (κ - α) * (disc m.discount (fun t => μ t .s) * G) = (κ - α) * 1)
      linarith
    have hs := h.disc_s measurable_const hB
    rw [disc_const_mul, h0] at hs
    simp only [Pi.single_eq_same] at hs
    have hρμ : disc m.discount (fun t => ρ t .s - μ t .s) = 0 := by
      rw [disc_sub (h.integrableOn_rho measurable_const hB .s)
        (h.integrableOn_mu measurable_const hB .s)]
      have hγ := m.discount_pos
      have : m.discount * (disc m.discount (fun t => ρ t .s) -
          disc m.discount (fun t => μ t .s)) = 0 := by
        rw [hG] at hXv; linarith
      exact (mul_eq_zero.1 this).resolve_left hγ.ne'
    have hae := ae_eq_zero_of_disc_eq_zero
      (fun t ht => sub_nonneg.2 (h.activity_le t ht _))
      (IntegrableOn.congr_fun ((h.integrableOn_rho measurable_const hB .s).sub
        (h.integrableOn_mu measurable_const hB .s)) (fun t _ => by simp only [Pi.sub_apply]; ring)
        measurableSet_Ioi) hρμ
    filter_upwards [hae, hYae ρ μ h hYz] with t ht ht'
    exact ⟨by linarith, ht'⟩
  · obtain ⟨ρ, h, h0, -⟩ := exists_law_isolatingLaw m hβ le_rfl zero_le_one
      (p₀ := Pi.single .s 1) fun x => by by_cases hx : x = .s <;> simp [hx]
    exact ⟨ρ, h, h0⟩
  · intro ρ h h0
    rw [key ρ _ h h0, disc_eq_zero_of_ae (Eventually.of_forall fun t => by simp [isolatingLaw]),
      disc_eq_zero_of_ae (Eventually.of_forall fun t => by simp [isolatingLaw])]
    ring
  · intro ρ μ h h0
    rw [key ρ μ h h0]
    have := hX0 ρ μ h
    have := hY ρ μ h
    have : 0 ≤ κ - α := by linarith
    positivity
  · intro hα1 ρ μ h h0 hc
    rw [key ρ μ h h0] at hc
    have h1 := hX0 ρ μ h
    have h2 := hY ρ μ h
    have hk : 0 ≤ κ - α := by linarith
    have hA : 0 ≤ (κ - α) * disc m.discount (fun t => μ t .s) := mul_nonneg hk h1
    have hB' : 0 ≤ (1 - α) * disc m.discount (fun t => μ t .a + μ t .i) :=
      mul_nonneg (by linarith) h2
    have hYz : disc m.discount (fun t => μ t .a + μ t .i) = 0 :=
      (mul_eq_zero.1 (by linarith : (1 - α) * disc m.discount
        (fun t => μ t .a + μ t .i) = 0)).resolve_left (by linarith)
    have hXz : α < κ → disc m.discount (fun t => μ t .s) = 0 := fun hlt =>
      (mul_eq_zero.1 (by linarith : (κ - α) * disc m.discount
        (fun t => μ t .s) = 0)).resolve_left (by linarith)
    have hsae : α < κ → ∀ᵐ t ∂volume.restrict (Ioi 0), μ t .s = 0 := fun hlt =>
      ae_eq_zero_of_disc_eq_zero (fun t ht => h.activity_nonneg t ht _)
        (h.integrableOn_mu measurable_const hB .s) (hXz hlt)
    by_cases hlt : α < κ
    · filter_upwards [hYae ρ μ h hYz, hsae hlt] with t ht hs
      exact ⟨ht.1, ht.2, fun _ => hs⟩
    · filter_upwards [hYae ρ μ h hYz] with t ht
      exact ⟨ht.1, ht.2, fun h' => absurd h' hlt⟩
  · intro heq ρ μ h h0 hae
    rw [key ρ μ h h0, ← heq, sub_self, zero_mul, zero_add,
      disc_eq_zero_of_ae (by filter_upwards [hae] with t ht; simp [ht.1, ht.2]), mul_zero]

/-! ### The fully observed mean-field equilibrium -/

/-- **Without infectious activity, being active when susceptible and isolating when infected is
optimal in the presymptomatic-spread mean-field game.** Let `m` be agent parameters, let the
infectious activity be `β_t = 0`, and let `α` be a measurable activity reward with
`0 ≤ α_t ≤ 1` for `t ≥ 0`. From every nonnegative initial weights `p₀`, the stationary feedback
law with activity `1` in `s` and `0` in every other state (`isolatingLaw 1`) is optimal with
some value (`IsOptimalFrom`), over all state–activity laws. This holds in particular under the
mean field of the isolating equilibrium of `isolation_threshold_and_equilibrium` (item 5), whose
reward `∑_θ p(θ) (ρ_0(s; θ) + ρ_t(r; θ))` lies in `[0, 1]`.

Source: S. Y. Olmez, S. Aggarwal, J. W. Kim, E. Miehling, T. Başar, M. West and P. G. Mehta,
"Modeling Presymptomatic Spread in Epidemics via Mean-Field Games", arXiv:2111.10422v1,
Proposition 2(1) (in the fully observed mean-field equilibrium, the optimal control of a single
agent is this stationary law), stated there for the equilibrium's reward; the statement for every
measurable reward in `[0, 1]` and every nonnegative initial weights is ours. -/
theorem isOptimalFrom_noInfection (m : AgentParams) {α : ℝ → ℝ} (hα : Measurable α)
    (hα0 : ∀ t, 0 ≤ t → 0 ≤ α t) (hα1 : ∀ t, 0 ≤ t → α t ≤ 1) {p₀ : AgentState → ℝ}
    (hp₀ : ∀ x, 0 ≤ p₀ x) :
    ∃ v, IsOptimalFrom m (fun _ => 0) α (isolatingLaw 1) p₀ v := by
  have hB : ∀ t : ℝ, 0 ≤ t → |(fun _ => (0 : ℝ)) t| ≤ 0 := fun _ _ => by simp
  have hA : ∀ t, 0 ≤ t → |α t| ≤ 1 := fun t ht => abs_le.2 ⟨by linarith [hα0 t ht], hα1 t ht⟩
  set V := phiBarA m * p₀ .a + phiBarI m * p₀ .i + p₀ .r * m.terminalCost .r +
    p₀ .d * m.terminalCost .d with hV
  -- the susceptible weight is constant
  have hsconst : ∀ ρ μ, IsStateActivityLaw m (fun _ => 0) ρ μ → ρ 0 = p₀ →
      ∀ t, 0 ≤ t → ρ t .s = p₀ .s := by
    intro ρ μ h h0 t ht
    have := h.s_eq t ht
    simp only [mul_zero, zero_mul, intervalIntegral.integral_zero, sub_zero] at this
    rw [this, h0]
  have hint : IntegrableOn (fun t => Real.exp (-(m.discount * t)) * (-(α t * p₀ .s))) (Ioi 0) :=
    integrableOn_disc m.discount_pos (C := p₀ .s)
      ((hα.mul measurable_const).neg.aestronglyMeasurable) fun t ht => by
        rw [abs_neg, abs_mul, abs_of_nonneg (hp₀ .s)]
        exact mul_le_of_le_one_left (hp₀ .s) ((hA t ht))
  refine ⟨disc m.discount (fun t => -(α t * p₀ .s)) + V,
    isOptimalFrom_of (isFeedbackLaw_isolatingLaw zero_le_one le_rfl) ?_ ?_ ?_⟩
  · obtain ⟨ρ, h, h0, -⟩ := exists_law_isolatingLaw m le_rfl zero_le_one le_rfl hp₀
    exact ⟨ρ, h, h0⟩
  · intro ρ h h0
    rw [h.cost_eq measurable_const hB hα hA, h0,
      disc_eq_zero_of_ae (f := fun t => (1 - α t) * (isolatingLaw 1 t .a * ρ t .a +
        isolatingLaw 1 t .i * ρ t .i)) (Eventually.of_forall fun t => by simp [isolatingLaw])]
    congr 1
    rw [add_zero]
    exact disc_congr fun t ht => by
      simp only [isolatingLaw, ↓reduceIte, mul_zero, zero_sub, one_mul, hsconst ρ _ h h0 t ht]
      ring
  · intro ρ μ h h0
    rw [h.cost_eq measurable_const hB hα hA, h0]
    have h1 : disc m.discount (fun t => -(α t * p₀ .s)) ≤
        disc m.discount (fun t => (m.rateSA * phiBarA m * (fun _ => (0 : ℝ)) t - α t) * μ t .s) :=
      disc_mono hint (h.integrableOn_disc_mu measurable_const hB .s
        (c := fun t => m.rateSA * phiBarA m * 0 - α t) (measurable_const.sub hα) (C := 1)
        (fun t ht => by simpa using hA t ht)) fun t ht => by
          have := h.activity_le t ht .s
          rw [hsconst ρ μ h h0 t ht] at this
          have := hα0 t ht
          have := h.activity_nonneg t ht .s
          simp only [mul_zero, zero_sub, neg_mul]
          nlinarith
    have h2 : 0 ≤ disc m.discount (fun t => (1 - α t) * (μ t .a + μ t .i)) :=
      disc_nonneg fun t ht => mul_nonneg (by linarith [hα1 t ht])
        (add_nonneg (h.activity_nonneg t ht _) (h.activity_nonneg t ht _))
    linarith

/-- **Equilibrium of the infectious activity for a given activity reward.** For a set `Θ` of
agent attributes with weights `p θ`, agent parameters `m θ`, feedback laws `ψ θ`, state weights
`ρ θ`, an infectious-activity process `β` and an activity-reward process `α`: `β` is measurable
with `0 ≤ β_t ≤ 1` for `t ≥ 0`; `α` is measurable and bounded on `[0, ∞)`; for every `θ`, `ρ θ`
with the activity weights `ψ_t(x; θ) ρ_t(x; θ)` is a state–activity law under `β`; for `t ≥ 0`,
`β_t` is the `p`-weighted activity `β_t = ∑_θ p(θ) ∑_{x ∈ {a, i}} ψ_t(x; θ) ρ_t(x; θ)` (the sum
`∑'` over `Θ`, which is `0` for a family that is not summable); and for every `θ`, `ψ θ` is
optimal from the initial weights `ρ θ 0` with some value (`IsOptimalFrom`) for `m θ`, `β` and
`α`.

Source: Olmez et al., arXiv:2111.10422v1, Section II.C (the space `M` of mean-field processes, for
`β`, and the best-response condition `U = Ψ(β, α)` of Definition 1, restricted to feedback laws in
Remark 2) and equation (1a) (the infectious activity `β`). -/
structure IsEquilibriumForReward {Θ : Type*} (prob : Θ → ℝ) (m : Θ → AgentParams)
    (ψ : Θ → ℝ → AgentState → ℝ) (ρ : Θ → ℝ → AgentState → ℝ) (β α : ℝ → ℝ) : Prop where
  /-- The infectious activity is measurable. -/
  beta_measurable : Measurable β
  /-- The infectious activity lies in `[0, 1]` for `t ≥ 0`. -/
  beta_mem : ∀ t, 0 ≤ t → 0 ≤ β t ∧ β t ≤ 1
  /-- The activity reward is measurable. -/
  alpha_measurable : Measurable α
  /-- The activity reward is bounded on `[0, ∞)`. -/
  alpha_bounded : ∃ C, ∀ t, 0 ≤ t → |α t| ≤ C
  /-- The population flow of each attribute. -/
  law : ∀ θ, IsStateActivityLaw (m θ) β (ρ θ) (fun t x => ψ θ t x * ρ θ t x)
  /-- The `p`-weighted activity of infectious agents. -/
  beta_eq : ∀ t, 0 ≤ t → β t = ∑' θ, prob θ * (ψ θ t .a * ρ θ t .a + ψ θ t .i * ρ θ t .i)
  /-- Each attribute's feedback law is optimal from that attribute's initial weights. -/
  optimal : ∀ θ, ∃ v, IsOptimalFrom (m θ) β α (ψ θ) (ρ θ 0) v

/-- **Mean-field equilibrium of the presymptomatic-spread epidemic game.** For a set `Θ` of agent
attributes with weights `p θ`, agent parameters `m θ`, feedback laws `ψ θ`, state weights
`ρ θ` and mean-field processes `β`, `α`: an equilibrium of the infectious activity for the reward
`α` (`IsEquilibriumForReward`) in which, for `t ≥ 0`,
`α_t = ∑_θ p(θ) (ρ_t(r; θ) + ∑_{x ∈ {s, a, i}} ψ_t(x; θ) ρ_t(x; θ))` (the sum `∑'` over `Θ`).

Source: Olmez et al., arXiv:2111.10422v1, Section II.C (Definition 1: a fixed point
`Ξ(Ψ(β, α)) = (β, α)`, with `Ξ` given by (1)–(2) and restricted to feedback laws in Remark 2) and
Section III.B (the mean-field terms of feedback laws). -/
structure IsMeanFieldEquilibrium {Θ : Type*} (prob : Θ → ℝ) (m : Θ → AgentParams)
    (ψ : Θ → ℝ → AgentState → ℝ) (ρ : Θ → ℝ → AgentState → ℝ) (β α : ℝ → ℝ) : Prop
    extends IsEquilibriumForReward prob m ψ ρ β α where
  /-- The reward is the `p`-weighted activity of the population, the recovered counted as
  active. -/
  alpha_eq : ∀ t, 0 ≤ t → α t = ∑' θ, prob θ *
    (ρ θ t .r + (ψ θ t .s * ρ θ t .s + ψ θ t .a * ρ θ t .a + ψ θ t .i * ρ θ t .i))

-- Proposition 2 of the source: the isolating equilibrium, for countably many attributes.
private theorem fully_observed_equilibrium {Θ : Type*} [Countable Θ] (prob : Θ → ℝ)
    (hprob : ∀ θ, 0 ≤ prob θ) (hsum : HasSum prob 1) (m : Θ → AgentParams)
    (ρ₀ : Θ → AgentState → ℝ) (hρ₀ : ∀ θ x, 0 ≤ ρ₀ θ x) (hρ₀1 : ∀ θ, ∑ x, ρ₀ θ x = 1) :
    ∃ ρ : Θ → ℝ → AgentState → ℝ, (∀ θ, ρ θ 0 = ρ₀ θ) ∧
      IsMeanFieldEquilibrium prob m (fun _ => isolatingLaw 1) ρ (fun _ => 0)
        (fun t => ∑' θ, prob θ * (ρ₀ θ .s + ρ θ t .r)) ∧
      (∀ t, 0 ≤ t → 0 ≤ ∑' θ, prob θ * (ρ₀ θ .s + ρ θ t .r) ∧
        ∑' θ, prob θ * (ρ₀ θ .s + ρ θ t .r) ≤ 1) ∧
      ∀ θ t, 0 ≤ t → ρ θ t .s = ρ₀ θ .s := by
  choose ρ hρ h0 hc using fun θ =>
    exists_law_isolatingLaw (m θ) le_rfl zero_le_one le_rfl (hρ₀ θ)
  have hB : ∀ t : ℝ, 0 ≤ t → |(fun _ => (0 : ℝ)) t| ≤ 0 := fun _ _ => by simp
  have hs : ∀ θ t, 0 ≤ t → ρ θ t .s = ρ₀ θ .s := by
    intro θ t ht
    have := (hρ θ).s_eq t ht
    simp only [mul_zero, zero_mul, intervalIntegral.integral_zero, sub_zero] at this
    rw [this, h0]
  have hsr : ∀ θ t, 0 ≤ t → ρ₀ θ .s + ρ θ t .r ≤ 1 := by
    intro θ t ht
    have hsum' := (hρ θ).sum_eq measurable_const hB ht
    rw [h0, hρ₀1, sum_agentState] at hsum'
    have := (hρ θ).nonneg ht .a; have := (hρ θ).nonneg ht .i; have := (hρ θ).nonneg ht .d
    rw [← hs θ t ht]
    linarith
  have hαm : Measurable fun t => ∑' θ, prob θ * (ρ₀ θ .s + ρ θ t .r) :=
    Measurable.tsum fun θ => measurable_const.mul (measurable_const.add (hc θ .r).measurable)
  have hterm0 : ∀ θ t, 0 ≤ t → 0 ≤ prob θ * (ρ₀ θ .s + ρ θ t .r) := fun θ t ht =>
    mul_nonneg (hprob θ) (add_nonneg (hρ₀ θ .s) ((hρ θ).nonneg ht .r))
  have hterm1 : ∀ θ t, 0 ≤ t → prob θ * (ρ₀ θ .s + ρ θ t .r) ≤ prob θ := fun θ t ht =>
    mul_le_of_le_one_right (hprob θ) (hsr θ t ht)
  have hα0 : ∀ t, 0 ≤ t → 0 ≤ ∑' θ, prob θ * (ρ₀ θ .s + ρ θ t .r) := fun t ht =>
    tsum_nonneg fun θ => hterm0 θ t ht
  have hα1 : ∀ t, 0 ≤ t → ∑' θ, prob θ * (ρ₀ θ .s + ρ θ t .r) ≤ 1 := fun t ht => by
    rw [← hsum.tsum_eq]
    exact Summable.tsum_le_tsum (fun θ => hterm1 θ t ht)
      (Summable.of_nonneg_of_le (fun θ => hterm0 θ t ht) (fun θ => hterm1 θ t ht) hsum.summable)
      hsum.summable
  refine ⟨ρ, h0, ⟨⟨measurable_const, fun _ _ => ⟨le_rfl, zero_le_one⟩, hαm,
    ⟨1, fun t ht => abs_le.2 ⟨by linarith [hα0 t ht], hα1 t ht⟩⟩, hρ, ?_,
    fun θ => isOptimalFrom_noInfection (m θ) hαm hα0 hα1 fun x => (hρ θ).nonneg le_rfl x⟩, ?_⟩,
    fun t ht => ⟨hα0 t ht, hα1 t ht⟩, hs⟩
  · intro t _
    simp [isolatingLaw]
  · intro t ht
    refine tsum_congr fun θ => ?_
    simp only [isolatingLaw, ↓reduceIte, reduceCtorEq, one_mul, zero_mul, add_zero, hs θ t ht]
    ring

-- The threshold `β^crit = α / (λ^{SA} φ̄(a))` when `λ^{SA} φ̄(a) > 0`.
theorem lt_crit_iff (m : AgentParams) {β α : ℝ} (h : 0 < m.rateSA * phiBarA m) :
    β < α / (m.rateSA * phiBarA m) ↔ m.rateSA * β * phiBarA m < α := by
  rw [lt_div_iff₀ h]
  constructor <;> intro hh <;> linarith [show β * (m.rateSA * phiBarA m) =
    m.rateSA * β * phiBarA m by ring]

/-! ### Propositions 1 and 2 -/

/-- **Threshold activity and isolating equilibrium in the presymptomatic-spread mean-field game.**
Let `m` be agent parameters (rates `λ^{SA}`, `λ^{AI}`, `λ^{IR}`, `λ^{ID} ≥ 0`, discount `γ > 0`,
terminal cost `φ`), `φ̄(i) = (1 + λ^{IR} φ(r) + λ^{ID} φ(d)) / (γ + λ^{IR} + λ^{ID})` and
`φ̄(a) = λ^{AI} φ̄(i) / (γ + λ^{AI})`, and let the mean field be constant: `β_t = β ≥ 0` and
`α_t = α < 1`. Write `κ = λ^{SA} β φ̄(a)`, `δ_x` for the unit initial weight on the state `x`,
"`U ≡ c`" for the stationary feedback law with activity `c` in `s` and `0` in every other state,
"optimal with value `v`" for `IsOptimalFrom`, and "a.e." for almost every `t > 0`.

1. Infected agents isolate: from `δ_a` and from `δ_i`, `U ≡ 0` is optimal with value `φ̄(a)`,
   resp. `φ̄(i)`, and every state–activity law from `δ_a`, resp. `δ_i`, with that cost has
   `μ_t(a) = μ_t(i) = 0` a.e.
2. If `κ < α`, then `U ≡ 1` is optimal from `δ_s` with value `(κ - α) / (λ^{SA} β + γ)`, and
   every state–activity law from `δ_s` with that cost has `μ_t(s) = ρ_t(s)` and
   `μ_t(a) = μ_t(i) = 0` a.e.
3. If `α ≤ κ`, then `U ≡ 0` is optimal from `δ_s` with value `0`, and every state–activity law
   from `δ_s` with cost `0` has `μ_t(a) = μ_t(i) = 0` a.e., and `μ_t(s) = 0` a.e. if `α < κ`.
4. If `λ^{SA} φ̄(a) > 0`, then `κ < α` exactly when `β < β^crit = α / (λ^{SA} φ̄(a))`.
5. For a countable type `Θ` of attributes with a probability mass function `p` (weights
   `p(θ) ≥ 0` with sum `1`), agent parameters `m θ` and initial weights `ρ₀(·; θ) ≥ 0` summing to
   `1`, there are state weights `ρ` with `ρ_0 = ρ₀` such that `U ≡ 1` for every attribute, with
   `β = 0` and `α_t = ∑_θ p(θ) (ρ₀(s; θ) + ρ_t(r; θ))`, is a mean-field equilibrium
   (`IsMeanFieldEquilibrium`: each attribute's law is optimal from its initial weights given
   `(β, α)`, and `β` and `α` are the `p`-weighted activities of the infectious agents and of the
   population, the recovered counted as active); `0 ≤ α_t ≤ 1` for all `t ≥ 0`; and
   `ρ_t(s; θ) = ρ₀(s; θ)` for all `t ≥ 0`.

Source: Olmez et al., arXiv:2111.10422v1: Section III.A (the optimal action of an infected agent
is `U^opt = 0`, with values `φ̄(i)` and `φ̄(a)`), Proposition 1 (items 2 and 3 under
`φ̄(i) > 0`: the optimal control of a susceptible agent is `U^opt = 1`, resp. `0`, with its
value; the source takes the optimal control to be unique, Section III.A and Remark 2),
Remark 4 (`β^crit`) and Proposition 2 in Section III.B (item 5). The source checks only that
these controls attain the values: its Appendix A treats `β̄ < β^crit` and `β̄ > β^crit` by
checking stationary solutions of the HJB equation, and Proposition 1's form of the threshold,
`β̄ < ᾱ / (λ^{SA} φ̄(a))`, needs `λ^{SA} φ̄(a) > 0`. Standard; not stated in the cited source:
the almost-everywhere form of the uniqueness and its proof, the statement without the source's
`φ̄(i) > 0`, `α > 0` and `β < 1`, and the optimisation over all state–activity laws, which
include those of the source's controls adapted to `σ(X_t)`. Two consequences are separate
declarations: `cost_eq_zero_at_threshold`, that at `α = κ` every law of a susceptible agent whose
infected states isolate is optimal (derived here), and `isOptimalFrom_noInfection`, the
optimality of the equilibrium's feedback law from every nonnegative initial law (after
Proposition 2(1)). -/
theorem isolation_threshold_and_equilibrium (m : AgentParams) {β α : ℝ} (hβ : 0 ≤ β)
    (hα : α < 1) :
    (IsOptimalFrom m (fun _ => β) (fun _ => α) (isolatingLaw 0) (Pi.single .a 1) (phiBarA m) ∧
      IsOptimalFrom m (fun _ => β) (fun _ => α) (isolatingLaw 0) (Pi.single .i 1) (phiBarI m) ∧
      (∀ ρ μ, IsStateActivityLaw m (fun _ => β) ρ μ → ρ 0 = Pi.single .a 1 →
        cost m (fun _ => α) ρ μ = phiBarA m →
        ∀ᵐ t ∂volume.restrict (Ioi 0), μ t .a = 0 ∧ μ t .i = 0) ∧
      (∀ ρ μ, IsStateActivityLaw m (fun _ => β) ρ μ → ρ 0 = Pi.single .i 1 →
        cost m (fun _ => α) ρ μ = phiBarI m →
        ∀ᵐ t ∂volume.restrict (Ioi 0), μ t .a = 0 ∧ μ t .i = 0)) ∧
    (m.rateSA * β * phiBarA m < α →
      IsOptimalFrom m (fun _ => β) (fun _ => α) (isolatingLaw 1) (Pi.single .s 1)
          ((m.rateSA * β * phiBarA m - α) / (m.rateSA * β + m.discount)) ∧
        ∀ ρ μ, IsStateActivityLaw m (fun _ => β) ρ μ → ρ 0 = Pi.single .s 1 →
          cost m (fun _ => α) ρ μ =
            (m.rateSA * β * phiBarA m - α) / (m.rateSA * β + m.discount) →
          ∀ᵐ t ∂volume.restrict (Ioi 0), μ t .s = ρ t .s ∧ μ t .a = 0 ∧ μ t .i = 0) ∧
    (α ≤ m.rateSA * β * phiBarA m →
      IsOptimalFrom m (fun _ => β) (fun _ => α) (isolatingLaw 0) (Pi.single .s 1) 0 ∧
        ∀ ρ μ, IsStateActivityLaw m (fun _ => β) ρ μ → ρ 0 = Pi.single .s 1 →
          cost m (fun _ => α) ρ μ = 0 →
          ∀ᵐ t ∂volume.restrict (Ioi 0), μ t .a = 0 ∧ μ t .i = 0 ∧
            (α < m.rateSA * β * phiBarA m → μ t .s = 0)) ∧
    (0 < m.rateSA * phiBarA m →
      (β < α / (m.rateSA * phiBarA m) ↔ m.rateSA * β * phiBarA m < α)) ∧
    (∀ (Θ : Type) [Countable Θ] (prob : Θ → ℝ), (∀ θ, 0 ≤ prob θ) → HasSum prob 1 →
      ∀ (ms : Θ → AgentParams) (ρ₀ : Θ → AgentState → ℝ), (∀ θ x, 0 ≤ ρ₀ θ x) →
        (∀ θ, ∑ x, ρ₀ θ x = 1) →
        ∃ ρ : Θ → ℝ → AgentState → ℝ, (∀ θ, ρ θ 0 = ρ₀ θ) ∧
          IsMeanFieldEquilibrium prob ms (fun _ => isolatingLaw 1) ρ (fun _ => 0)
            (fun t => ∑' θ, prob θ * (ρ₀ θ .s + ρ θ t .r)) ∧
          (∀ t, 0 ≤ t → 0 ≤ ∑' θ, prob θ * (ρ₀ θ .s + ρ θ t .r) ∧
            ∑' θ, prob θ * (ρ₀ θ .s + ρ θ t .r) ≤ 1) ∧
          ∀ θ t, 0 ≤ t → ρ θ t .s = ρ₀ θ .s) := by
  have hpos : ∀ y x : AgentState, 0 ≤ (Pi.single y (1 : ℝ) : AgentState → ℝ) x := fun y x => by
    by_cases hx : x = y
    · subst hx; simp
    · simp [hx]
  obtain ⟨hA, hAu⟩ := infected_isolate m hβ hα.le (Pi.single .a 1) (hpos .a) (by simp)
  obtain ⟨hI, hIu⟩ := infected_isolate m hβ hα.le (Pi.single .i 1) (hpos .i) (by simp)
  obtain ⟨h1, h2⟩ := susceptible_threshold m hβ hα.le
  refine ⟨⟨by simpa using hA, by simpa using hI,
    fun ρ μ h h0 hc => hAu hα ρ μ h h0 (by simpa using hc),
    fun ρ μ h h0 hc => hIu hα ρ μ h h0 (by simpa using hc)⟩,
    fun hlt => ⟨(h1 hlt).1, (h1 hlt).2 hα⟩,
    fun hle => ⟨(h2 hle).1, (h2 hle).2.1 hα⟩,
    fun hp => lt_crit_iff m hp,
    fun Θ _ prob hprob hsum ms ρ₀ hρ₀ hρ₀1 =>
      fully_observed_equilibrium prob hprob hsum ms ρ₀ hρ₀ hρ₀1⟩

/-- **At the isolation threshold of the presymptomatic-spread mean-field game, every law of a
susceptible agent that isolates its infected states has cost `0`.** Let `m` be agent parameters
(rates `λ^{SA}`, `λ^{AI}`, `λ^{IR}`, `λ^{ID} ≥ 0`, discount `γ > 0`, terminal cost `φ`), let the
mean field be constant, `β_t = β ≥ 0` and `α_t = α < 1`, and let `α = κ = λ^{SA} β φ̄(a)`, with
`φ̄(a)` as in `isolation_threshold_and_equilibrium`. Every state–activity law `(ρ, μ)` under `β`
from the unit weight on `s` with `μ_t(a) = μ_t(i) = 0` for almost every `t > 0` has cost `0`,
the optimal value there, whatever its activity in `s`: at the threshold, every activity of a
susceptible agent whose infected states isolate is optimal, stationary or not.

Derived here, not stated in the source: for `β̄ ≥ β^crit`, Proposition 1 of S. Y. Olmez,
S. Aggarwal, J. W. Kim, E. Miehling, T. Başar, M. West and P. G. Mehta, "Modeling Presymptomatic
Spread in Epidemics via Mean-Field Games", arXiv:2111.10422v1, states only that `U ≡ 0` is
optimal with value `0`; the source assumes the optimal control unique (Section III.A,
Remark 2), and its Appendix A treats `β̄ > β^crit` only. -/
theorem cost_eq_zero_at_threshold (m : AgentParams) {β α : ℝ} (hβ : 0 ≤ β) (hα : α < 1)
    (heq : α = m.rateSA * β * phiBarA m) (ρ μ : ℝ → AgentState → ℝ)
    (h : IsStateActivityLaw m (fun _ => β) ρ μ) (h0 : ρ 0 = Pi.single .s 1)
    (hiso : ∀ᵐ t ∂volume.restrict (Ioi 0), μ t .a = 0 ∧ μ t .i = 0) :
    cost m (fun _ => α) ρ μ = 0 :=
  ((susceptible_threshold m hβ hα.le).2 heq.le).2.2 heq ρ μ h h0 hiso

end Domains.Biology.Epidemiology.PresymptomaticMeanFieldGame
