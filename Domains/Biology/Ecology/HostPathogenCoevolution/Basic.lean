/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.SEIRGlobalStability
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
import MathlibExt.Analysis.Control.Barbalat
import MathlibExt.Analysis.ODE.BarrierDissipation
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Host–pathogen dynamics with density-dependent mortality

Susceptible hosts `S` and infected hosts `I`, which neither reproduce nor recover, with host
resistance `x₁` and pathogen virulence `x₂`, total density `N = S + I` and mortality
`m(N) = m₀ + m₁ N`, evolve by

  `S' = b(x₁) S - β(x₁ - x₂) S I - m(N) S`,   `I' = β(x₁ - x₂) S I - α(x₂) I - m(N) I`

(`Params.IsSolution`), with birth rate `b`, disease-induced death rate `α` and transmission
rate `β`. The basic reproduction number is
`R₀ = β(x₁ - x₂) (b(x₁) - m₀) / ((b(x₁) + α(x₂)) m₁)` (`Params.R0`) and the endemic equilibrium
is `S* = ((b + α) m₁ + (m₀ + α) β) / β²`, `I* = (β (b - m₀) - (b + α) m₁) / β²`
(`Params.endemicS`, `Params.endemicI`).

## Main results

With `m₀, m₁ > 0` and `b(x₁), α(x₂), β(x₁ - x₂) > 0`:

* `Params.infection_threshold`: the per-capita growth rate `β S₀ - α - m(S₀)` of infected
  hosts at the infection-free state `(S₀, 0)`, `S₀ = (b - m₀) / m₁`, equals `(b + α) (R₀ - 1)`,
  so it is positive iff `R₀ > 1`; and the model has an equilibrium with `S, I > 0` iff
  `R₀ > 1`, and then only `(S*, I*)`.
* `Params.endemic_globallyAsymptoticallyStable`: for `R₀ > 1`, `(S*, I*)` is Lyapunov stable
  and attracts every solution that starts in the open positive quadrant.

## Implementation notes

The Lyapunov function is `V = g(S*, S) + g(I*, I)` with the Volterra function
`g(a, x) = x - a - a log (x / a)` (`MathlibExt.Biology.Epidemiology.SEIRVital.volterra`). Along
solutions in the open quadrant `V̇ = -m₁ ((S - S*) + (I - I*))²`, which vanishes on the whole
line `S + I = S* + I*`, so convergence needs an invariance step, done here along each
trajectory rather than with a semiflow. `V` is nonincreasing, so the solution stays in a box
`[m, M]²` with `m > 0`; the dissipation bound and
`MathlibExt.Analysis.ODE.BarrierDissipation.tendsto_zero_of_dissipation` give `N → N*`; then
`N'` is Lipschitz, so Barbălat's lemma gives `N' → 0`, and
`N' = (b + α) (S - S*) - (α + m₀ + m₁ (N + N*)) (N - N*)` gives `S → S*` and `I → I*`.

## References

* Y. Yang, C. Ma and J. Zu, *Coevolutionary dynamics of host-pathogen interaction with
  density-dependent mortality*, J. Math. Biol. 85 (2022), article 15, model (2), condition (3),
  equilibrium (4) and Proposition 1. <https://doi.org/10.1007/s00285-022-01782-8>
-/

@[expose] public section

open Filter Set Real
open scoped Topology

namespace Domains.Biology.Ecology.HostPathogenCoevolution

open MathlibExt.Biology.Epidemiology.SEIRVital (volterra volterra_nonneg hasDerivAt_volterra
  le_of_volterra_le le_two_mul_of_volterra_le sq_le_volterra)

/-- **Host–pathogen model with density-dependent mortality.** The birth rate `b(x₁)` of
susceptible hosts as a function of host resistance `x₁`, the disease-induced death rate `α(x₂)`
as a function of pathogen virulence `x₂`, the transmission rate `β(x₁ - x₂)` as a function of
`x₁ - x₂`, and the mortality `m(N) = m₀ + m₁ N` of all hosts at total density `N`, with
`m₀ > 0` and `m₁ > 0`.

Yang, Ma and Zu's version: also `b' < 0`, `α' > 0` and `β' < 0`, and all rates positive.

Source: Y. Yang, C. Ma and J. Zu, J. Math. Biol. 85 (2022) 15, model (2). -/
structure Params where
  /-- Birth rate of susceptible hosts, as a function of host resistance `x₁`. -/
  b : ℝ → ℝ
  /-- Disease-induced death rate, as a function of pathogen virulence `x₂`. -/
  α : ℝ → ℝ
  /-- Transmission rate, as a function of `x₁ - x₂`. -/
  β : ℝ → ℝ
  /-- Density-independent mortality `m₀`. -/
  m₀ : ℝ
  /-- Strength `m₁` of density-dependent mortality. -/
  m₁ : ℝ
  /-- The density-independent mortality is positive. -/
  m₀_pos : 0 < m₀
  /-- The density dependence is positive. -/
  m₁_pos : 0 < m₁

namespace Params

variable (P : Params)

-- The mortality `m(N) = m₀ + m₁ N` at total host density `N`.
def mortality (N : ℝ) : ℝ := P.m₀ + P.m₁ * N

/-- **Basic reproduction number of the host–pathogen model.** The number
`R₀ = β(x₁ - x₂) (b(x₁) - m₀) / ((b(x₁) + α(x₂)) m₁)` at host resistance `x₁` and pathogen
virulence `x₂`, with a quotient by `0` read as `0`.

Yang, Ma and Zu's version: the same number, for positive rates.

Source: Yang, Ma and Zu (2022), condition (3). -/
noncomputable def R0 (x₁ x₂ : ℝ) : ℝ :=
  P.β (x₁ - x₂) * (P.b x₁ - P.m₀) / ((P.b x₁ + P.α x₂) * P.m₁)

/-- **Endemic susceptible density of the host–pathogen model.** The density
`S* = ((b(x₁) + α(x₂)) m₁ + (m₀ + α(x₂)) β(x₁ - x₂)) / β(x₁ - x₂)²`, with a quotient by `0` read
as `0`.

Yang, Ma and Zu's version: the same formula, for positive rates and `R₀ > 1`.

Source: Yang, Ma and Zu (2022), equation (4). -/
noncomputable def endemicS (x₁ x₂ : ℝ) : ℝ :=
  ((P.b x₁ + P.α x₂) * P.m₁ + (P.m₀ + P.α x₂) * P.β (x₁ - x₂)) / P.β (x₁ - x₂) ^ 2

/-- **Endemic infected density of the host–pathogen model.** The density
`I* = (β(x₁ - x₂) (b(x₁) - m₀) - (b(x₁) + α(x₂)) m₁) / β(x₁ - x₂)²`, with a quotient by `0`
read as `0`.

Yang, Ma and Zu's version: the same formula, for positive rates and `R₀ > 1`.

Source: Yang, Ma and Zu (2022), equation (4). -/
noncomputable def endemicI (x₁ x₂ : ℝ) : ℝ :=
  (P.β (x₁ - x₂) * (P.b x₁ - P.m₀) - (P.b x₁ + P.α x₂) * P.m₁) / P.β (x₁ - x₂) ^ 2

/-- **Solutions of the host–pathogen model.** At host resistance `x₁` and pathogen virulence
`x₂`, the curves `S, I` satisfy `S' = b(x₁) S - β(x₁ - x₂) S I - m(S + I) S` and
`I' = β(x₁ - x₂) S I - α(x₂) I - m(S + I) I` at every `t ≥ 0`, with `m(N) = m₀ + m₁ N`; the
derivative at `t = 0` is two-sided.

Source: Yang, Ma and Zu (2022), model (2). -/
structure IsSolution (x₁ x₂ : ℝ) (S I : ℝ → ℝ) : Prop where
  /-- The susceptible equation. -/
  susceptible : ∀ t, 0 ≤ t →
    HasDerivAt S (P.b x₁ * S t - P.β (x₁ - x₂) * S t * I t - P.mortality (S t + I t) * S t) t
  /-- The infected equation. -/
  infected : ∀ t, 0 ≤ t →
    HasDerivAt I (P.β (x₁ - x₂) * S t * I t - P.α x₂ * I t - P.mortality (S t + I t) * I t) t

/-! ### The endemic equilibrium -/

section Equilibrium

variable {P} {x₁ x₂ : ℝ}

theorem endemic_sum (hβ : P.β (x₁ - x₂) ≠ 0) :
    P.endemicS x₁ x₂ + P.endemicI x₁ x₂ = (P.b x₁ + P.α x₂) / P.β (x₁ - x₂) := by
  simp only [endemicS, endemicI]
  field_simp
  ring

-- The equilibrium equations: `b - β I* - m(N*) = 0` and `β S* - α - m(N*) = 0`.
theorem endemic_eq_susceptible (hβ : P.β (x₁ - x₂) ≠ 0) :
    P.b x₁ - P.β (x₁ - x₂) * P.endemicI x₁ x₂ -
      P.mortality (P.endemicS x₁ x₂ + P.endemicI x₁ x₂) = 0 := by
  simp only [mortality, endemicS, endemicI]
  field_simp
  ring

theorem endemic_eq_infected (hβ : P.β (x₁ - x₂) ≠ 0) :
    P.β (x₁ - x₂) * P.endemicS x₁ x₂ - P.α x₂ -
      P.mortality (P.endemicS x₁ x₂ + P.endemicI x₁ x₂) = 0 := by
  simp only [mortality, endemicS, endemicI]
  field_simp
  ring

theorem endemicI_eq (hβ : P.β (x₁ - x₂) ≠ 0) (hbα : P.b x₁ + P.α x₂ ≠ 0) :
    P.endemicI x₁ x₂ = (P.b x₁ + P.α x₂) * P.m₁ * (P.R0 x₁ x₂ - 1) / P.β (x₁ - x₂) ^ 2 := by
  have hm := P.m₁_pos.ne'
  simp only [endemicI, R0]
  field_simp

theorem endemicI_pos_iff (hb : 0 < P.b x₁) (hα : 0 < P.α x₂) (hβ : 0 < P.β (x₁ - x₂)) :
    0 < P.endemicI x₁ x₂ ↔ 1 < P.R0 x₁ x₂ := by
  rw [endemicI_eq hβ.ne' (by positivity)]
  have h1 : 0 < (P.b x₁ + P.α x₂) * P.m₁ := mul_pos (by positivity) P.m₁_pos
  constructor
  · intro h
    by_contra hle
    push Not at hle
    have : (P.b x₁ + P.α x₂) * P.m₁ * (P.R0 x₁ x₂ - 1) / P.β (x₁ - x₂) ^ 2 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos h1.le (by linarith))
        (by positivity)
    linarith
  · intro h
    exact div_pos (mul_pos h1 (by linarith)) (by positivity)

theorem endemicS_pos (hb : 0 < P.b x₁) (hα : 0 < P.α x₂) (hβ : 0 < P.β (x₁ - x₂)) :
    0 < P.endemicS x₁ x₂ := by
  have := P.m₀_pos
  have := P.m₁_pos
  simp only [endemicS]
  positivity

end Equilibrium

/-! ### The infection threshold -/

section Threshold

variable {P} {x₁ x₂ : ℝ}

-- The growth rate of infected hosts at the infection-free state `(S₀, 0)`, `S₀ = (b - m₀) / m₁`,
-- is `(b + α) (R₀ - 1)`.
theorem infectedGrowth_diseaseFree (hbα : P.b x₁ + P.α x₂ ≠ 0) :
    P.β (x₁ - x₂) * ((P.b x₁ - P.m₀) / P.m₁) - P.α x₂ - P.mortality ((P.b x₁ - P.m₀) / P.m₁) =
      (P.b x₁ + P.α x₂) * (P.R0 x₁ x₂ - 1) := by
  have hm := P.m₁_pos.ne'
  simp only [mortality, R0]
  field_simp
  ring

-- An equilibrium with `S, I > 0` is `(S*, I*)`.
theorem eq_endemic_of_equilibrium (hβ : P.β (x₁ - x₂) ≠ 0) {S I : ℝ} (hS : S ≠ 0) (hI : I ≠ 0)
    (h1 : P.b x₁ * S - P.β (x₁ - x₂) * S * I - P.mortality (S + I) * S = 0)
    (h2 : P.β (x₁ - x₂) * S * I - P.α x₂ * I - P.mortality (S + I) * I = 0) :
    S = P.endemicS x₁ x₂ ∧ I = P.endemicI x₁ x₂ := by
  have e1 : P.b x₁ - P.β (x₁ - x₂) * I - P.mortality (S + I) = 0 := by
    have : (P.b x₁ - P.β (x₁ - x₂) * I - P.mortality (S + I)) * S = 0 := by linear_combination h1
    exact (mul_eq_zero.1 this).resolve_right hS
  have e2 : P.β (x₁ - x₂) * S - P.α x₂ - P.mortality (S + I) = 0 := by
    have : (P.β (x₁ - x₂) * S - P.α x₂ - P.mortality (S + I)) * I = 0 := by linear_combination h2
    exact (mul_eq_zero.1 this).resolve_right hI
  have hm := P.m₁_pos.ne'
  -- `β N = b + α`, then `S` from the second equation
  have hN : S + I = (P.b x₁ + P.α x₂) / P.β (x₁ - x₂) := by
    rw [eq_div_iff hβ]
    linear_combination e2 - e1
  have hS' : S = P.endemicS x₁ x₂ := by
    simp only [mortality] at e2
    rw [hN] at e2
    simp only [endemicS]
    field_simp
    field_simp at e2
    linear_combination e2
  refine ⟨hS', ?_⟩
  have := endemic_sum (P := P) hβ
  linarith

/-- **Infection threshold of the host–pathogen model.** Let `m₀, m₁ > 0`, and let the rates
`b(x₁)`, `α(x₂)` and `β(x₁ - x₂)` at host resistance `x₁` and pathogen virulence `x₂` be
positive. Then:

* at the infection-free state `(S₀, 0)` with `S₀ = (b(x₁) - m₀) / m₁`, which is an
  equilibrium, the per-capita growth rate of infected hosts, `β(x₁ - x₂) S₀ - α(x₂) - m(S₀)`, is
  positive iff `R₀ > 1`;
* the model has an equilibrium with `S > 0` and `I > 0` iff `R₀ > 1`, and every such
  equilibrium is `(S*, I*)`.

Yang, Ma and Zu's version: condition (3), `R₀ > 1`, for the initial spread of the pathogen
and the existence of `(S*, I*)`.

Source: Yang, Ma and Zu (2022), condition (3) and equation (4). -/
theorem infection_threshold (hb : 0 < P.b x₁) (hα : 0 < P.α x₂) (hβ : 0 < P.β (x₁ - x₂)) :
    (P.b x₁ * ((P.b x₁ - P.m₀) / P.m₁) - P.β (x₁ - x₂) * ((P.b x₁ - P.m₀) / P.m₁) * 0 -
        P.mortality ((P.b x₁ - P.m₀) / P.m₁ + 0) * ((P.b x₁ - P.m₀) / P.m₁) = 0) ∧
      (0 < P.β (x₁ - x₂) * ((P.b x₁ - P.m₀) / P.m₁) - P.α x₂ -
          P.mortality ((P.b x₁ - P.m₀) / P.m₁) ↔ 1 < P.R0 x₁ x₂) ∧
      ((∃ S I : ℝ, 0 < S ∧ 0 < I ∧
          P.b x₁ * S - P.β (x₁ - x₂) * S * I - P.mortality (S + I) * S = 0 ∧
          P.β (x₁ - x₂) * S * I - P.α x₂ * I - P.mortality (S + I) * I = 0) ↔
        1 < P.R0 x₁ x₂) ∧
      ∀ S I : ℝ, 0 < S → 0 < I →
        P.b x₁ * S - P.β (x₁ - x₂) * S * I - P.mortality (S + I) * S = 0 →
        P.β (x₁ - x₂) * S * I - P.α x₂ * I - P.mortality (S + I) * I = 0 →
        S = P.endemicS x₁ x₂ ∧ I = P.endemicI x₁ x₂ := by
  have hm := P.m₁_pos.ne'
  have hbα : 0 < P.b x₁ + P.α x₂ := by positivity
  refine ⟨?_, ?_, ⟨?_, ?_⟩, fun S I hS hI h1 h2 => eq_endemic_of_equilibrium hβ.ne' hS.ne' hI.ne'
    h1 h2⟩
  · simp only [mortality]
    field_simp
    ring
  · rw [infectedGrowth_diseaseFree hbα.ne']
    constructor
    · intro h
      by_contra hle
      push Not at hle
      nlinarith
    · intro h
      exact mul_pos hbα (by linarith)
  · rintro ⟨S, I, hS, hI, h1, h2⟩
    obtain ⟨-, rfl⟩ := eq_endemic_of_equilibrium hβ.ne' hS.ne' hI.ne' h1 h2
    exact (endemicI_pos_iff hb hα hβ).1 hI
  · intro hR
    refine ⟨P.endemicS x₁ x₂, P.endemicI x₁ x₂, endemicS_pos hb hα hβ,
      (endemicI_pos_iff hb hα hβ).2 hR, ?_, ?_⟩
    · linear_combination P.endemicS x₁ x₂ * endemic_eq_susceptible (P := P) hβ.ne'
    · linear_combination P.endemicI x₁ x₂ * endemic_eq_infected (P := P) hβ.ne'

end Threshold

/-! ### Global stability of the endemic equilibrium -/

-- The Lyapunov function `V(S, I) = g(S*, S) + g(I*, I)`, with the Volterra function
-- `g(a, x) = x - a - a log (x / a)`.
noncomputable def lyapunov (x₁ x₂ S I : ℝ) : ℝ :=
  volterra (P.endemicS x₁ x₂) S + volterra (P.endemicI x₁ x₂) I

end Params

/-! ### Calculus on `[0, ∞)` -/

-- A bound on a derivative on `[0, ∞)` gives a Lipschitz bound there.
private theorem abs_sub_le_of_hasDerivAt {u u' : ℝ → ℝ} {L : ℝ}
    (hd : ∀ t, 0 ≤ t → HasDerivAt u (u' t) t) (hb : ∀ t, 0 ≤ t → |u' t| ≤ L) :
    ∀ s t, 0 ≤ s → 0 ≤ t → |u t - u s| ≤ L * |t - s| := by
  intro s t hs ht
  have := (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le (f := u) (f' := u')
    (fun x hx => (hd x hx).hasDerivWithinAt)
    (fun x hx => by simpa [Real.norm_eq_abs] using hb x hx) (mem_Ici.2 hs) (mem_Ici.2 ht)
  simpa [Real.norm_eq_abs] using this

-- Barbălat's lemma in derivative form: if `F` converges and its derivative `g` on `[0, ∞)` is
-- Lipschitz there, then `g → 0`. A case of
-- `MetaMathlibExt.tendsto_zero_of_uniformContinuousOn_Ici_of_integral_tendsto`.
private theorem tendsto_zero_of_hasDerivAt_of_lipschitz {F g : ℝ → ℝ} {c L : ℝ}
    (hF : Tendsto F atTop (𝓝 c)) (hd : ∀ t, 0 ≤ t → HasDerivAt F (g t) t) (hL : 0 ≤ L)
    (hg : ∀ s t, 0 ≤ s → 0 ≤ t → |g t - g s| ≤ L * |t - s|) : Tendsto g atTop (𝓝 0) := by
  have hcont : ContinuousOn g (Ici 0) := by
    intro x hx
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    refine ⟨ε / (L + 1), by positivity, fun y hy hxy => ?_⟩
    rw [Real.dist_eq] at hxy ⊢
    calc |g y - g x| ≤ L * |y - x| := hg x y hx hy
      _ ≤ L * (ε / (L + 1)) := by gcongr
      _ < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith
  have huc : UniformContinuousOn g (Ici 0) := by
    rw [Metric.uniformContinuousOn_iff]
    intro ε hε
    refine ⟨ε / (L + 1), by positivity, fun x hx y hy hxy => ?_⟩
    rw [Real.dist_eq] at hxy ⊢
    calc |g x - g y| ≤ L * |x - y| := hg y x hy hx
      _ ≤ L * (ε / (L + 1)) := by gcongr
      _ < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith
  refine MetaMathlibExt.tendsto_zero_of_uniformContinuousOn_Ici_of_integral_tendsto huc
    (L := c - F 0) ?_
  have hlim : Tendsto (fun t => F t - F 0) atTop (𝓝 (c - F 0)) := hF.sub_const _
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F)]
  · intro x hx
    rw [uIcc_of_le ht] at hx
    exact hd x hx.1
  · exact (hcont.mono fun x hx => by
      rw [uIcc_of_le ht] at hx; exact hx.1).intervalIntegrable

namespace Params

section Stability

variable {P : Params} {x₁ x₂ : ℝ} {S I : ℝ → ℝ}

namespace IsSolution

theorem continuousOn_S (h : P.IsSolution x₁ x₂ S I) : ContinuousOn S (Ici 0) :=
  fun t ht => (h.susceptible t ht).continuousAt.continuousWithinAt

theorem continuousOn_I (h : P.IsSolution x₁ x₂ S I) : ContinuousOn I (Ici 0) :=
  fun t ht => (h.infected t ht).continuousAt.continuousWithinAt

-- The open positive quadrant is forward invariant: `S' = S (b - β I - m(N))`, and likewise
-- for `I`, with continuous coefficients.
theorem S_pos (h : P.IsSolution x₁ x₂ S I) (hS0 : 0 < S 0) {t : ℝ} (ht : 0 ≤ t) : 0 < S t := by
  refine MathlibExt.Analysis.ODE.BarrierDissipation.pos_of_hasDerivWithinAt_eq_mul
    (g := fun t => P.b x₁ - P.β (x₁ - x₂) * I t - P.mortality (S t + I t)) ?_ ?_ hS0 ht
  · exact (continuousOn_const.sub (continuousOn_const.mul h.continuousOn_I)).sub
      (continuousOn_const.add (continuousOn_const.mul (h.continuousOn_S.add h.continuousOn_I)))
  · intro t ht
    exact (h.susceptible t ht).hasDerivWithinAt.congr_deriv (by ring)

theorem I_pos (h : P.IsSolution x₁ x₂ S I) (hI0 : 0 < I 0) {t : ℝ} (ht : 0 ≤ t) : 0 < I t := by
  refine MathlibExt.Analysis.ODE.BarrierDissipation.pos_of_hasDerivWithinAt_eq_mul
    (g := fun t => P.β (x₁ - x₂) * S t - P.α x₂ - P.mortality (S t + I t)) ?_ ?_ hI0 ht
  · exact ((continuousOn_const.mul h.continuousOn_S).sub continuousOn_const).sub
      (continuousOn_const.add (continuousOn_const.mul (h.continuousOn_S.add h.continuousOn_I)))
  · intro t ht
    exact (h.infected t ht).hasDerivWithinAt.congr_deriv (by ring)

-- Along solutions in the open quadrant, `V̇ = -m₁ ((S - S*) + (I - I*))²`.
theorem hasDerivAt_lyapunov (h : P.IsSolution x₁ x₂ S I) (hβ : P.β (x₁ - x₂) ≠ 0)
    (ha : P.endemicS x₁ x₂ ≠ 0) (hc : P.endemicI x₁ x₂ ≠ 0) {t : ℝ} (ht : 0 ≤ t)
    (hS : S t ≠ 0) (hI : I t ≠ 0) :
    HasDerivAt (fun s => P.lyapunov x₁ x₂ (S s) (I s))
      (-(P.m₁ * (S t + I t - (P.endemicS x₁ x₂ + P.endemicI x₁ x₂)) ^ 2)) t := by
  have h1 := (hasDerivAt_volterra ha hS).comp t (h.susceptible t ht)
  have h2 := (hasDerivAt_volterra hc hI).comp t (h.infected t ht)
  refine (h1.add h2).congr_deriv ?_
  have eS := endemic_eq_susceptible (P := P) hβ
  have eI := endemic_eq_infected (P := P) hβ
  set a := P.endemicS x₁ x₂
  set c := P.endemicI x₁ x₂
  have k1 : (1 - a / S t) * (P.b x₁ * S t - P.β (x₁ - x₂) * S t * I t -
      P.mortality (S t + I t) * S t) =
      (S t - a) * (P.b x₁ - P.β (x₁ - x₂) * I t - P.mortality (S t + I t)) := by
    field_simp
  have k2 : (1 - c / I t) * (P.β (x₁ - x₂) * S t * I t - P.α x₂ * I t -
      P.mortality (S t + I t) * I t) =
      (I t - c) * (P.β (x₁ - x₂) * S t - P.α x₂ - P.mortality (S t + I t)) := by
    field_simp
  rw [k1, k2]
  simp only [mortality] at eS eI ⊢
  linear_combination (S t - a) * eS + (I t - c) * eI

section Invariance

variable (h : P.IsSolution x₁ x₂ S I) (hb : 0 < P.b x₁) (hα : 0 < P.α x₂)
  (hβ : 0 < P.β (x₁ - x₂)) (hR : 1 < P.R0 x₁ x₂) (hS0 : 0 < S 0) (hI0 : 0 < I 0)
include h hb hα hβ hR hS0 hI0

-- `V` is nonincreasing along a solution that starts in the open quadrant.
theorem lyapunov_antitoneOn :
    AntitoneOn (fun t => P.lyapunov x₁ x₂ (S t) (I t)) (Ici 0) := by
  have ha := endemicS_pos hb hα hβ
  have hc := (endemicI_pos_iff hb hα hβ).2 hR
  have hm₁ := P.m₁_pos
  have hd : ∀ x, 0 ≤ x → HasDerivAt (fun s => P.lyapunov x₁ x₂ (S s) (I s))
      (-(P.m₁ * (S x + I x - (P.endemicS x₁ x₂ + P.endemicI x₁ x₂)) ^ 2)) x := fun x hx =>
    h.hasDerivAt_lyapunov hβ.ne' ha.ne' hc.ne' hx (h.S_pos hS0 hx).ne' (h.I_pos hI0 hx).ne'
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).hasDerivWithinAt) (fun x _ => ?_)
  have := sq_nonneg (S x + I x - (P.endemicS x₁ x₂ + P.endemicI x₁ x₂))
  nlinarith

theorem lyapunov_le_initial {t : ℝ} (ht : 0 ≤ t) :
    P.lyapunov x₁ x₂ (S t) (I t) ≤ P.lyapunov x₁ x₂ (S 0) (I 0) :=
  h.lyapunov_antitoneOn hb hα hβ hR hS0 hI0 (mem_Ici.2 le_rfl) (mem_Ici.2 ht) ht

-- Persistence and boundedness: `S, I ≤ 2 (V(0) + S*) + 2 (V(0) + I*)`.
theorem le_bound {t : ℝ} (ht : 0 ≤ t) :
    S t ≤ 2 * (P.lyapunov x₁ x₂ (S 0) (I 0) + P.endemicS x₁ x₂) +
        2 * (P.lyapunov x₁ x₂ (S 0) (I 0) + P.endemicI x₁ x₂) ∧
      I t ≤ 2 * (P.lyapunov x₁ x₂ (S 0) (I 0) + P.endemicS x₁ x₂) +
        2 * (P.lyapunov x₁ x₂ (S 0) (I 0) + P.endemicI x₁ x₂) := by
  have ha := endemicS_pos hb hα hβ
  have hc := (endemicI_pos_iff hb hα hβ).2 hR
  have hSp := h.S_pos hS0 ht
  have hIp := h.I_pos hI0 ht
  have hle := h.lyapunov_le_initial hb hα hβ hR hS0 hI0 ht
  have v1 := volterra_nonneg ha hSp
  have v2 := volterra_nonneg hc hIp
  have v3 := volterra_nonneg ha hS0
  have v4 := volterra_nonneg hc hI0
  simp only [lyapunov] at hle ⊢
  have e1 := le_two_mul_of_volterra_le ha hSp (C := volterra (P.endemicS x₁ x₂) (S 0) +
    volterra (P.endemicI x₁ x₂) (I 0)) (by linarith)
  have e2 := le_two_mul_of_volterra_le hc hIp (C := volterra (P.endemicS x₁ x₂) (S 0) +
    volterra (P.endemicI x₁ x₂) (I 0)) (by linarith)
  constructor <;> linarith

end Invariance

-- `|p - q - r| ≤ |p| + |q| + |r|`.
private theorem abs_sub_sub_le (p q r : ℝ) : |p - q - r| ≤ |p| + |q| + |r| := by
  have h1 := abs_sub (p - q) r
  have h2 := abs_sub p q
  linarith

-- On the box `(0, B]²`, the right-hand sides of the model are bounded.
theorem abs_rates_le {B Sv Iv : ℝ} (hb : 0 < P.b x₁) (hα : 0 < P.α x₂)
    (hβ : 0 < P.β (x₁ - x₂)) (hS : 0 < Sv) (hI : 0 < Iv) (hSB : Sv ≤ B) (hIB : Iv ≤ B) :
    |P.b x₁ * Sv - P.β (x₁ - x₂) * Sv * Iv - P.mortality (Sv + Iv) * Sv| ≤
        P.b x₁ * B + P.β (x₁ - x₂) * B * B + (P.m₀ + P.m₁ * (2 * B)) * B ∧
      |P.β (x₁ - x₂) * Sv * Iv - P.α x₂ * Iv - P.mortality (Sv + Iv) * Iv| ≤
        P.β (x₁ - x₂) * B * B + P.α x₂ * B + (P.m₀ + P.m₁ * (2 * B)) * B := by
  have hm₀ := P.m₀_pos
  have hm₁ := P.m₁_pos
  have hm : 0 < P.mortality (Sv + Iv) := by simp only [mortality]; positivity
  have hmB : P.mortality (Sv + Iv) ≤ P.m₀ + P.m₁ * (2 * B) := by
    simp only [mortality]
    have : Sv + Iv ≤ 2 * B := by linarith
    nlinarith
  have hB : 0 < B := hS.trans_le hSB
  have p1 : P.b x₁ * Sv ≤ P.b x₁ * B := mul_le_mul_of_nonneg_left hSB hb.le
  have p2 : P.β (x₁ - x₂) * Sv * Iv ≤ P.β (x₁ - x₂) * B * B :=
    mul_le_mul (mul_le_mul_of_nonneg_left hSB hβ.le) hIB hI.le (by positivity)
  have p3 : P.mortality (Sv + Iv) * Sv ≤ (P.m₀ + P.m₁ * (2 * B)) * B :=
    mul_le_mul hmB hSB hS.le (by positivity)
  have p4 : P.α x₂ * Iv ≤ P.α x₂ * B := mul_le_mul_of_nonneg_left hIB hα.le
  have p5 : P.mortality (Sv + Iv) * Iv ≤ (P.m₀ + P.m₁ * (2 * B)) * B :=
    mul_le_mul hmB hIB hI.le (by positivity)
  constructor
  · refine (abs_sub_sub_le _ _ _).trans ?_
    rw [abs_of_pos (by positivity), abs_of_pos (by positivity), abs_of_pos (by positivity)]
    linarith
  · refine (abs_sub_sub_le _ _ _).trans ?_
    rw [abs_of_pos (by positivity), abs_of_pos (by positivity), abs_of_pos (by positivity)]
    linarith

section Convergence

variable (h : P.IsSolution x₁ x₂ S I) (hb : 0 < P.b x₁) (hα : 0 < P.α x₂)
  (hβ : 0 < P.β (x₁ - x₂)) (hR : 1 < P.R0 x₁ x₂) (hS0 : 0 < S 0) (hI0 : 0 < I 0)
include h hb hα hβ hR hS0 hI0

-- A solution starting in the open quadrant stays in a box `(0, B]²`, on which the
-- derivatives of `S`, `I` and `N` are bounded by `K`.
theorem exists_bounds : ∃ B K : ℝ, 0 ≤ K ∧ ∀ t, 0 ≤ t →
    (0 < S t ∧ S t ≤ B) ∧ (0 < I t ∧ I t ≤ B) ∧
    |P.b x₁ * S t - P.β (x₁ - x₂) * S t * I t - P.mortality (S t + I t) * S t| ≤ K ∧
    |P.β (x₁ - x₂) * S t * I t - P.α x₂ * I t - P.mortality (S t + I t) * I t| ≤ K := by
  set B := 2 * (P.lyapunov x₁ x₂ (S 0) (I 0) + P.endemicS x₁ x₂) +
    2 * (P.lyapunov x₁ x₂ (S 0) (I 0) + P.endemicI x₁ x₂)
  refine ⟨B, P.b x₁ * B + P.β (x₁ - x₂) * B * B + (P.m₀ + P.m₁ * (2 * B)) * B +
    (P.β (x₁ - x₂) * B * B + P.α x₂ * B + (P.m₀ + P.m₁ * (2 * B)) * B), ?_, fun t ht => ?_⟩
  · have hB : 0 < B := (h.S_pos hS0 le_rfl).trans_le (h.le_bound hb hα hβ hR hS0 hI0 le_rfl).1
    have := P.m₀_pos
    have := P.m₁_pos
    positivity
  have hSp := h.S_pos hS0 ht
  have hIp := h.I_pos hI0 ht
  obtain ⟨hSB, hIB⟩ := h.le_bound hb hα hβ hR hS0 hI0 ht
  obtain ⟨k1, k2⟩ := abs_rates_le hb hα hβ hSp hIp hSB hIB
  have q1 : 0 ≤ P.β (x₁ - x₂) * B * B + P.α x₂ * B + (P.m₀ + P.m₁ * (2 * B)) * B :=
    (abs_nonneg _).trans k2
  have q2 : 0 ≤ P.b x₁ * B + P.β (x₁ - x₂) * B * B + (P.m₀ + P.m₁ * (2 * B)) * B :=
    (abs_nonneg _).trans k1
  exact ⟨⟨hSp, hSB⟩, ⟨hIp, hIB⟩, by linarith, by linarith⟩

-- The total density converges: `N → N* = S* + I*`.
theorem tendsto_total :
    Tendsto (fun t => S t + I t) atTop (𝓝 (P.endemicS x₁ x₂ + P.endemicI x₁ x₂)) := by
  have ha := endemicS_pos hb hα hβ
  have hc := (endemicI_pos_iff hb hα hβ).2 hR
  have hm₁ := P.m₁_pos
  obtain ⟨B, K, hK, hbd⟩ := h.exists_bounds hb hα hβ hR hS0 hI0
  have hWanti := h.lyapunov_antitoneOn hb hα hβ hR hS0 hI0
  have hWd : ∀ t, 0 ≤ t → HasDerivAt (fun s => P.lyapunov x₁ x₂ (S s) (I s))
      (-(P.m₁ * (S t + I t - (P.endemicS x₁ x₂ + P.endemicI x₁ x₂)) ^ 2)) t := fun t ht =>
    h.hasDerivAt_lyapunov hβ.ne' ha.ne' hc.ne' ht (hbd t ht).1.1.ne' (hbd t ht).2.1.1.ne'
  have hNd : ∀ t, 0 ≤ t → HasDerivAt (fun t => S t + I t)
      ((P.b x₁ * S t - P.β (x₁ - x₂) * S t * I t - P.mortality (S t + I t) * S t) +
        (P.β (x₁ - x₂) * S t * I t - P.α x₂ * I t - P.mortality (S t + I t) * I t)) t :=
    fun t ht => (h.susceptible t ht).add (h.infected t ht)
  have hNL := abs_sub_le_of_hasDerivAt hNd (L := K + K) fun t ht =>
    (abs_add_le _ _).trans (add_le_add (hbd t ht).2.2.1 (hbd t ht).2.2.2)
  have hlim : Tendsto (fun t => |S t + I t - (P.endemicS x₁ x₂ + P.endemicI x₁ x₂)|) atTop
      (𝓝 0) := by
    refine MathlibExt.Analysis.ODE.BarrierDissipation.tendsto_zero_of_dissipation
      (W := fun s => P.lyapunov x₁ x₂ (S s) (I s)) (t₀ := 0) (M := K + K) (m := 0) hWanti
      (fun t ht => add_nonneg (volterra_nonneg ha (hbd t ht).1.1)
        (volterra_nonneg hc (hbd t ht).2.1.1)) (fun t _ => abs_nonneg _) ?_ ?_
    · intro s t hs hst
      have h1 := hNL s t hs (hs.trans hst)
      rw [abs_of_nonneg (sub_nonneg.2 hst)] at h1
      have h2 := abs_sub_abs_le_abs_sub (S t + I t - (P.endemicS x₁ x₂ + P.endemicI x₁ x₂))
        (S s + I s - (P.endemicS x₁ x₂ + P.endemicI x₁ x₂))
      have h3 : S t + I t - (P.endemicS x₁ x₂ + P.endemicI x₁ x₂) -
          (S s + I s - (P.endemicS x₁ x₂ + P.endemicI x₁ x₂)) = S t + I t - (S s + I s) := by
        ring
      rw [h3] at h2
      linarith
    · intro ε hε
      refine ⟨P.m₁ * ε ^ 2, by positivity, fun s t hs hst hge => ?_⟩
      refine MathlibExt.Analysis.ODE.BarrierDissipation.le_sub_of_deriv_le hs hst
        (fun τ hτ => (hWd τ hτ).hasDerivWithinAt) (fun τ hτ => ?_)
      have h2 : ε ^ 2 ≤ (S τ + I τ - (P.endemicS x₁ x₂ + P.endemicI x₁ x₂)) ^ 2 := by
        rw [← sq_abs (S τ + I τ - (P.endemicS x₁ x₂ + P.endemicI x₁ x₂))]
        exact pow_le_pow_left₀ hε.le (hge τ hτ) 2
      nlinarith
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Real.norm_eq_abs] using hlim

-- The rate of change of the total density tends to `0` (Barbălat's lemma):
-- `N' = b S - α I - m(N) N → 0`.
theorem tendsto_totalRate :
    Tendsto (fun t => P.b x₁ * S t - P.α x₂ * I t - P.mortality (S t + I t) * (S t + I t))
      atTop (𝓝 0) := by
  have hm₀ := P.m₀_pos
  have hm₁ := P.m₁_pos
  obtain ⟨B, K, hK, hbd⟩ := h.exists_bounds hb hα hβ hR hS0 hI0
  have hNd : ∀ t, 0 ≤ t → HasDerivAt (fun t => S t + I t)
      (P.b x₁ * S t - P.α x₂ * I t - P.mortality (S t + I t) * (S t + I t)) t := fun t ht =>
    ((h.susceptible t ht).add (h.infected t ht)).congr_deriv (by ring)
  have hSL := abs_sub_le_of_hasDerivAt h.susceptible fun t ht => (hbd t ht).2.2.1
  have hIL := abs_sub_le_of_hasDerivAt h.infected fun t ht => (hbd t ht).2.2.2
  have hNL := abs_sub_le_of_hasDerivAt (L := K + K)
    (fun t ht => (h.susceptible t ht).add (h.infected t ht)) fun t ht =>
    (abs_add_le _ _).trans (add_le_add (hbd t ht).2.2.1 (hbd t ht).2.2.2)
  have hB : 0 ≤ B := (hbd 0 le_rfl).1.1.le.trans (hbd 0 le_rfl).1.2
  set L := P.b x₁ * K + P.α x₂ * K + (P.m₀ + P.m₁ * (4 * B)) * (K + K) with hL
  have hL0 : 0 ≤ L := by positivity
  refine tendsto_zero_of_hasDerivAt_of_lipschitz (h.tendsto_total hb hα hβ hR hS0 hI0) hNd hL0
    fun s t hs ht => ?_
  have e : P.b x₁ * S t - P.α x₂ * I t - P.mortality (S t + I t) * (S t + I t) -
      (P.b x₁ * S s - P.α x₂ * I s - P.mortality (S s + I s) * (S s + I s)) =
      P.b x₁ * (S t - S s) - P.α x₂ * (I t - I s) -
        (P.m₀ + P.m₁ * ((S t + I t) + (S s + I s))) * (S t + I t - (S s + I s)) := by
    simp only [mortality]; ring
  obtain ⟨⟨hSt, hStB⟩, ⟨hIt, hItB⟩, -⟩ := hbd t ht
  obtain ⟨⟨hSs, hSsB⟩, ⟨hIs, hIsB⟩, -⟩ := hbd s hs
  have hmb : |P.m₀ + P.m₁ * ((S t + I t) + (S s + I s))| ≤ P.m₀ + P.m₁ * (4 * B) := by
    rw [abs_of_pos (by positivity)]
    have : (S t + I t) + (S s + I s) ≤ 4 * B := by linarith
    nlinarith
  have hN' : S t + I t - (S s + I s) = (S t + I t) - (S s + I s) := rfl
  rw [e]
  refine (abs_sub_sub_le _ _ _).trans ?_
  rw [abs_mul, abs_mul, abs_mul, abs_of_pos hb, abs_of_pos hα]
  have k1 := hSL s t hs ht
  have k2 := hIL s t hs ht
  have k3 := hNL s t hs ht
  have k4 : |P.m₀ + P.m₁ * ((S t + I t) + (S s + I s))| * |S t + I t - (S s + I s)| ≤
      (P.m₀ + P.m₁ * (4 * B)) * ((K + K) * |t - s|) :=
    mul_le_mul hmb k3 (abs_nonneg _) (by positivity)
  have k5 : P.b x₁ * |S t - S s| ≤ P.b x₁ * (K * |t - s|) := mul_le_mul_of_nonneg_left k1 hb.le
  have k6 : P.α x₂ * |I t - I s| ≤ P.α x₂ * (K * |t - s|) := mul_le_mul_of_nonneg_left k2 hα.le
  have : L * |t - s| = P.b x₁ * (K * |t - s|) + P.α x₂ * (K * |t - s|) +
      (P.m₀ + P.m₁ * (4 * B)) * ((K + K) * |t - s|) := by rw [hL]; ring
  linarith

/-- **Convergence to the endemic equilibrium.** Let `m₀, m₁ > 0`, let `b(x₁)`, `α(x₂)` and
`β(x₁ - x₂)` be positive and `R₀ > 1`. Every solution of the host–pathogen model with
`S(0) > 0` and `I(0) > 0` converges to `(S*, I*)`.

Source: Yang, Ma and Zu (2022), Proposition 1. -/
theorem tendsto_endemic :
    Tendsto (fun t => (S t, I t)) atTop (𝓝 (P.endemicS x₁ x₂, P.endemicI x₁ x₂)) := by
  have hN := h.tendsto_total hb hα hβ hR hS0 hI0
  have hΦ := h.tendsto_totalRate hb hα hβ hR hS0 hI0
  have hbα : 0 < P.b x₁ + P.α x₂ := by positivity
  have eS := endemic_eq_susceptible (P := P) hβ.ne'
  have eI := endemic_eq_infected (P := P) hβ.ne'
  -- `(b + α) (S - S*) = N' + (α + m₀ + m₁ (N + N*)) (N - N*)`
  have hkey : ∀ t, S t - P.endemicS x₁ x₂ =
      ((P.b x₁ * S t - P.α x₂ * I t - P.mortality (S t + I t) * (S t + I t)) +
        (P.α x₂ + P.m₀ + P.m₁ * ((S t + I t) + (P.endemicS x₁ x₂ + P.endemicI x₁ x₂))) *
          (S t + I t - (P.endemicS x₁ x₂ + P.endemicI x₁ x₂))) / (P.b x₁ + P.α x₂) := by
    intro t
    rw [eq_div_iff hbα.ne']
    simp only [mortality] at eS eI ⊢
    linear_combination (-P.endemicS x₁ x₂) * eS + (-P.endemicI x₁ x₂) * eI
  have h1 := (hΦ.add ((((hN.add_const (P.endemicS x₁ x₂ + P.endemicI x₁ x₂)).const_mul
    P.m₁).const_add (P.α x₂ + P.m₀)).mul
    (hN.sub_const (P.endemicS x₁ x₂ + P.endemicI x₁ x₂)))).div_const (P.b x₁ + P.α x₂)
  simp only [sub_self, mul_zero, add_zero, zero_div] at h1
  have hS : Tendsto S atTop (𝓝 (P.endemicS x₁ x₂)) := by
    have h2 := (h1.congr fun t => (hkey t).symm).add_const (P.endemicS x₁ x₂)
    simpa only [sub_add_cancel, zero_add] using h2
  have hI : Tendsto I atTop (𝓝 (P.endemicI x₁ x₂)) := by
    have h2 := hN.sub hS
    simpa only [add_sub_cancel_left] using h2
  exact hS.prodMk_nhds hI

end Convergence

end IsSolution

-- The Volterra function `g(a, ·)` is continuous at `a`, where it vanishes.
private theorem continuousAt_volterra {a : ℝ} (ha : 0 < a) : ContinuousAt (volterra a) a := by
  have hlog : ContinuousAt (fun x => log (x / a)) a :=
    (continuousAt_id.div_const a).log (by simp [ha.ne'])
  exact (continuousAt_id.sub continuousAt_const).sub (continuousAt_const.mul hlog)

private theorem volterra_self {a : ℝ} (ha : 0 < a) : volterra a a = 0 := by
  simp [volterra, div_self ha.ne']

/-- **Lyapunov stability of the endemic equilibrium.** Let `m₀, m₁ > 0`, let `b(x₁)`, `α(x₂)`
and `β(x₁ - x₂)` be positive and `R₀ > 1`. For every `ε > 0` there is `δ > 0` such that every
solution of the host–pathogen model with `S(0), I(0) > 0` within distance `δ` of `(S*, I*)`
stays within distance `ε` of it for all `t ≥ 0` (distance in the maximum norm of `ℝ × ℝ`).

Source: Yang, Ma and Zu (2022), Proposition 1. -/
theorem endemic_lyapunovStable (hb : 0 < P.b x₁) (hα : 0 < P.α x₂) (hβ : 0 < P.β (x₁ - x₂))
    (hR : 1 < P.R0 x₁ x₂) :
    ∀ ε > 0, ∃ δ > 0, ∀ S I : ℝ → ℝ, P.IsSolution x₁ x₂ S I → 0 < S 0 → 0 < I 0 →
      dist (S 0, I 0) (P.endemicS x₁ x₂, P.endemicI x₁ x₂) < δ →
      ∀ t, 0 ≤ t → dist (S t, I t) (P.endemicS x₁ x₂, P.endemicI x₁ x₂) < ε := by
  have ha := endemicS_pos hb hα hβ
  have hc := (endemicI_pos_iff hb hα hβ).2 hR
  intro ε hε
  have hMpos : 0 < 2 * (1 + P.endemicS x₁ x₂ + P.endemicI x₁ x₂) := by positivity
  obtain ⟨η, hηpos, hη1, hη2⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧
      η ≤ ε ^ 2 / (4 * (2 * (1 + P.endemicS x₁ x₂ + P.endemicI x₁ x₂))) :=
    ⟨min 1 (ε ^ 2 / (4 * (2 * (1 + P.endemicS x₁ x₂ + P.endemicI x₁ x₂)))),
      lt_min one_pos (by positivity), min_le_left _ _, min_le_right _ _⟩
  obtain ⟨δ₁, hδ₁, hS⟩ := Metric.continuousAt_iff.1 (continuousAt_volterra ha) (η / 2)
    (by positivity)
  obtain ⟨δ₂, hδ₂, hI⟩ := Metric.continuousAt_iff.1 (continuousAt_volterra hc) (η / 2)
    (by positivity)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun S I h hS0 hI0 hd t ht => ?_⟩
  rw [Prod.dist_eq, max_lt_iff] at hd
  have v1 := hS (hd.1.trans_le (min_le_left _ _))
  have v2 := hI (hd.2.trans_le (min_le_right _ _))
  rw [volterra_self ha, Real.dist_eq, sub_zero] at v1
  rw [volterra_self hc, Real.dist_eq, sub_zero] at v2
  have hle := h.lyapunov_le_initial hb hα hβ hR hS0 hI0 ht
  have hSp := h.S_pos hS0 ht
  have hIp := h.I_pos hI0 ht
  have w1 := volterra_nonneg ha hSp
  have w2 := volterra_nonneg hc hIp
  simp only [lyapunov] at hle
  have u1 := le_abs_self (volterra (P.endemicS x₁ x₂) (S 0))
  have u2 := le_abs_self (volterra (P.endemicI x₁ x₂) (I 0))
  have hSt : S t ≤ 2 * (1 + P.endemicS x₁ x₂ + P.endemicI x₁ x₂) := by
    have := le_two_mul_of_volterra_le ha hSp (C := 1) (by linarith)
    linarith
  have hIt : I t ≤ 2 * (1 + P.endemicS x₁ x₂ + P.endemicI x₁ x₂) := by
    have := le_two_mul_of_volterra_le hc hIp (C := 1) (by linarith)
    linarith
  have q1 := sq_le_volterra ha hSp (by linarith) hSt
  have q2 := sq_le_volterra hc hIp (by linarith) hIt
  have hηM : 2 * (2 * (1 + P.endemicS x₁ x₂ + P.endemicI x₁ x₂)) * η ≤ ε ^ 2 / 2 := by
    have := mul_le_mul_of_nonneg_left hη2 (by positivity :
      (0 : ℝ) ≤ 2 * (2 * (1 + P.endemicS x₁ x₂ + P.endemicI x₁ x₂)))
    have e : 2 * (2 * (1 + P.endemicS x₁ x₂ + P.endemicI x₁ x₂)) *
        (ε ^ 2 / (4 * (2 * (1 + P.endemicS x₁ x₂ + P.endemicI x₁ x₂)))) = ε ^ 2 / 2 := by
      field_simp
      ring
    linarith
  have hε2 : 0 < ε ^ 2 := by positivity
  have k1 : (S t - P.endemicS x₁ x₂) ^ 2 < ε ^ 2 := by nlinarith
  have k2 : (I t - P.endemicI x₁ x₂) ^ 2 < ε ^ 2 := by nlinarith
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
  exact ⟨abs_lt.2 (abs_lt_of_sq_lt_sq' k1 hε.le), abs_lt.2 (abs_lt_of_sq_lt_sq' k2 hε.le)⟩

/-- **Global asymptotic stability of the endemic equilibrium.** Let `m₀, m₁ > 0`, let the rates
`b(x₁)`, `α(x₂)` and `β(x₁ - x₂)` at host resistance `x₁` and pathogen virulence `x₂` be
positive, and let `R₀ > 1`. Then the endemic equilibrium `(S*, I*)` of the host–pathogen model
is Lyapunov stable relative to the open positive quadrant (for every `ε > 0` there is `δ > 0`
such that every solution with `S(0), I(0) > 0` within distance `δ` of `(S*, I*)` stays within
distance `ε` of it for all `t ≥ 0`), and every solution with `S(0) > 0` and `I(0) > 0`
converges to `(S*, I*)`.

Source: Yang, Ma and Zu (2022), Proposition 1. -/
theorem endemic_globallyAsymptoticallyStable (hb : 0 < P.b x₁) (hα : 0 < P.α x₂)
    (hβ : 0 < P.β (x₁ - x₂)) (hR : 1 < P.R0 x₁ x₂) :
    (∀ ε > 0, ∃ δ > 0, ∀ S I : ℝ → ℝ, P.IsSolution x₁ x₂ S I → 0 < S 0 → 0 < I 0 →
      dist (S 0, I 0) (P.endemicS x₁ x₂, P.endemicI x₁ x₂) < δ →
      ∀ t, 0 ≤ t → dist (S t, I t) (P.endemicS x₁ x₂, P.endemicI x₁ x₂) < ε) ∧
    ∀ S I : ℝ → ℝ, P.IsSolution x₁ x₂ S I → 0 < S 0 → 0 < I 0 →
      Tendsto (fun t => (S t, I t)) atTop (𝓝 (P.endemicS x₁ x₂, P.endemicI x₁ x₂)) :=
  ⟨endemic_lyapunovStable hb hα hβ hR, fun _ _ h hS0 hI0 =>
    h.tendsto_endemic hb hα hβ hR hS0 hI0⟩

end Stability

end Params

end Domains.Biology.Ecology.HostPathogenCoevolution
