/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Calculus.CaputoFabrizioDeriv
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

/-!
# The Caputo–Fabrizio SIS model with mixed fractional order

Balzotti, D'Ovidio, Lai and Loreti study the SIS model in which only the susceptible class
evolves with a fractional order `α ∈ [0, 1)`, through the Caputo–Fabrizio derivative with lower
terminal `0` and scaling factor `M = M(α)`:

  `ᶜᶠDᵅ S = -F(S, I) I`,   `I' = F(S, I) I`,   `F(S, I) = β S / (S + I) - γ`.

Differentiating the first equation turns it into the first-order system
`M S' = -(1 - α) (F(S, I) I)' - α F(S, I) I`, `I' = F(S, I) I`, along which
`P(S, I) = M S + α I + (1 - α) (β - γ - β I / (S + I)) I` is conserved. Solving `P(S, I) = P`
for `S` gives `S = g(I)`, with `g` explicit, and leaves the scalar equation
`I' = (β - γ - β I / (g(I) + I)) I`, whose equilibria are `0` and the endemic level
`E = (β - γ) P / (α (β - γ) + M γ)`.

This file defines the model, its solutions (absolutely continuous; the fractional equation holds
at every `t ≥ 0`, `t = 0` included, and the other equations at almost every `t ≥ 0`) and these
quantities, and proves the algebraic facts that need no dynamics.

## Main definitions

* `Assumptions`: the standing assumptions on the parameters and the initial data.
* `netRate`, `conservedQuantity`, `susceptibleOfInfected`, `reducedField`, `endemicLevel`.
* `IsCaputoFabrizioSolution`, `IsFirstOrderSolution`, `IsReducedSolution`: solutions of the
  Caputo–Fabrizio system, of the first-order system and of the scalar equation.

## Main results

* `Assumptions.endemicLevel_pos`: if `β / γ > 1`, the endemic level is positive.
* `IsCaputoFabrizioSolution.netRate_mul_eq_zero`: a solution of the Caputo–Fabrizio system has
  `F(S₀, I₀) I₀ = 0`, since the Caputo–Fabrizio derivative vanishes at `t = 0`.
* `susceptibleOfInfected_one`: for `α = 1` and `M(1) = 1`, `g(x) = S₀ + I₀ - x` when
  `S₀ + I₀ ≥ 0`.

## References

* C. Balzotti, M. D'Ovidio, A. C. Lai and P. Loreti, *Effects of fractional derivatives with
  different orders in SIS epidemic models*, Computation 9 (2021), 89,
  doi:10.3390/computation9080089; preprint arXiv:2107.02877, Section 3: system (12),
  conditions (14) and (15), Theorem 2 and Propositions 1 and 2.
-/

@[expose] public noncomputable section

open MeasureTheory Set MetaMathlibExt

namespace Domains.Biology.Epidemiology.CaputoFabrizioSIS

/-- **Standing assumptions** of the Caputo–Fabrizio SIS model: the order satisfies `α < 1`, the
infection and recovery rates satisfy `β > 0` and `γ > 0`, the initial data satisfy `S₀ ≥ 0`,
`I₀ ≥ 0` and `S₀ + I₀ > 0`, and `γ < α / (1 - α)` and `α ≤ M`, where `M` is the value `M(α)` of
the scaling factor at the order `α`.

Source: Balzotti, D'Ovidio, Lai and Loreti (2021), arXiv:2107.02877, Section 3, system (12) and
conditions (14) and (15). -/
structure Assumptions (M α β γ S₀ I₀ : ℝ) : Prop where
  /-- The order is less than `1`. -/
  order_lt_one : α < 1
  /-- The infection rate is positive. -/
  infection_pos : 0 < β
  /-- The recovery rate is positive. -/
  recovery_pos : 0 < γ
  /-- The initial susceptible population is nonnegative. -/
  susceptible_nonneg : 0 ≤ S₀
  /-- The initial infected population is nonnegative. -/
  infected_nonneg : 0 ≤ I₀
  /-- The initial total population is positive. -/
  total_pos : 0 < S₀ + I₀
  /-- The recovery rate is below `α / (1 - α)`. -/
  recovery_lt : γ < α / (1 - α)
  /-- The scaling factor at the order `α` is at least `α`. -/
  order_le_scaling : α ≤ M

/-- **Net growth rate of the infected class**, `F(S, I) = β S / (S + I) - γ`. With Lean's
convention `x / 0 = 0` it is `-γ` when `S + I = 0`.

Source: Balzotti, D'Ovidio, Lai and Loreti (2021), arXiv:2107.02877, system (12). -/
def netRate (β γ S I : ℝ) : ℝ :=
  β * S / (S + I) - γ

/-- **The quantity `P(S, I) = M S + α I + (1 - α) (β - γ - β I / (S + I)) I`**, which the source
shows to be constant along solutions of the first-order system; its value `P(S₀, I₀)` at the
initial data is the source's `P_α(S₀, I₀)`. With Lean's convention `x / 0 = 0` the quotient is `0`
when `S + I = 0`.

Source: Balzotti, D'Ovidio, Lai and Loreti (2021), arXiv:2107.02877, Theorem 2 and equation (19). -/
def conservedQuantity (M α β γ S I : ℝ) : ℝ :=
  M * S + α * I + (1 - α) * (β - γ - β * I / (S + I)) * I

/-- **Susceptibles as a function of the infected**,
`g(x) = (-B x + P / 2 + √((B x - P / 2)² - C x² + M P x)) / M` with
`B = (α + M + (1 - α) (β - γ)) / 2` and `C = M (α - (1 - α) γ)`, where `P` stands for the value of
the quantity `P(S, I)`. Lean's `√` is `0` on negative numbers, and with `x / 0 = 0` the value is
`0` when `M = 0`.

Source: Balzotti, D'Ovidio, Lai and Loreti (2021), arXiv:2107.02877, Theorem 2 (the function
`g_α`, with `P = P_α(S₀, I₀)`). -/
def susceptibleOfInfected (M α β γ P x : ℝ) : ℝ :=
  let B := (α + M + (1 - α) * (β - γ)) / 2
  let C := M * (α - (1 - α) * γ)
  (-(B * x) + P / 2 + √((B * x - P / 2) ^ 2 - C * x ^ 2 + M * P * x)) / M

/-- **Reduced vector field** `f(x) = (β - γ - β x / (g(x) + x)) x`, the right-hand side of the
scalar equation for the infected class, where
`g(x) = (-B x + P / 2 + √((B x - P / 2)² - C x² + M P x)) / M` with
`B = (α + M + (1 - α) (β - γ)) / 2` and `C = M (α - (1 - α) γ)` is the susceptibles as a function of
the infected, for the value `P` of the quantity `P(S, I)`. With Lean's conventions `√y = 0` for
`y < 0` and `x / 0 = 0`, the quotient is `0` when `g(x) + x = 0`.

Source: Balzotti, D'Ovidio, Lai and Loreti (2021), arXiv:2107.02877, equation (17). -/
def reducedField (M α β γ P x : ℝ) : ℝ :=
  (β - γ - β * x / (susceptibleOfInfected M α β γ P x + x)) * x

/-- **Endemic level** `E = (β - γ) P / (α (β - γ) + M γ)`, for the value `P` of the quantity
`P(S, I)`; it is `0` when `α (β - γ) + M γ = 0`, by Lean's convention `x / 0 = 0`.

Source: Balzotti, D'Ovidio, Lai and Loreti (2021), arXiv:2107.02877, Proposition 1 (`E_α`, with
`P = P_α(S₀, I₀)`). -/
def endemicLevel (M α β γ P : ℝ) : ℝ :=
  (β - γ) * P / (α * (β - γ) + M * γ)

/-- **Solution of the Caputo–Fabrizio system.** `(S, I)` solves, for `t ≥ 0`,
`ᶜᶠDᵅ S(t) = -F(S(t), I(t)) I(t)`, `I' = F(S, I) I`, `S(0) = S₀`, `I(0) = I₀`, where `ᶜᶠDᵅ` is the
Caputo–Fabrizio derivative of order `α` with lower terminal `0` and scaling factor `M`, and
`F(S, I) = β S / (S + I) - γ` (`-γ` where `S + I = 0`, by Lean's convention `x / 0 = 0`). Here
`S` and `I` are absolutely continuous on `[0, T]` for every `T ≥ 0`, the fractional equation holds
at every `t ≥ 0`, and the equation for `I` holds at almost every `t ≥ 0`, with a two-sided
derivative.

Source: Balzotti, D'Ovidio, Lai and Loreti (2021), arXiv:2107.02877, system (12). -/
structure IsCaputoFabrizioSolution (M α β γ S₀ I₀ : ℝ) (S I : ℝ → ℝ) : Prop where
  /-- The initial susceptible population is `S₀`. -/
  susceptible_zero : S 0 = S₀
  /-- The initial infected population is `I₀`. -/
  infected_zero : I 0 = I₀
  /-- `S` is absolutely continuous on `[0, T]` for every `T ≥ 0`. -/
  absolutelyContinuous_susceptible :
    ∀ T, 0 ≤ T → AbsolutelyContinuousOnInterval S 0 T
  /-- `I` is absolutely continuous on `[0, T]` for every `T ≥ 0`. -/
  absolutelyContinuous_infected :
    ∀ T, 0 ≤ T → AbsolutelyContinuousOnInterval I 0 T
  /-- The susceptible class follows the Caputo–Fabrizio equation at every `t ≥ 0`. -/
  caputoFabrizioDeriv_susceptible : ∀ t, 0 ≤ t →
    caputoFabrizioDeriv M α 0 S t = -(netRate β γ (S t) (I t) * I t)
  /-- The infected class follows `I' = F(S, I) I` at almost every `t ≥ 0`. -/
  hasDerivAt_infected : ∀ᵐ t ∂(volume.restrict (Ici 0)),
    HasDerivAt I (netRate β γ (S t) (I t) * I t) t

/-- **Solution of the first-order system.** `(S, I)` solves, for `t ≥ 0`,
`M S' = -(1 - α) (F(S, I) I)' - α F(S, I) I`, `I' = F(S, I) I`, `S(0) = S₀`, `I(0) = I₀`, where
`F(S, I) = β S / (S + I) - γ` (`-γ` where `S + I = 0`, by Lean's convention `x / 0 = 0`). Here
`S`, `I` and the product `F(S, I) I`, which the system differentiates, are absolutely continuous
on `[0, T]` for every `T ≥ 0`, and both equations hold at almost every `t ≥ 0`, with two-sided
derivatives.

Source: Balzotti, D'Ovidio, Lai and Loreti (2021), arXiv:2107.02877, system (18) in the proof of
Theorem 2. -/
structure IsFirstOrderSolution (M α β γ S₀ I₀ : ℝ) (S I : ℝ → ℝ) : Prop where
  /-- The initial susceptible population is `S₀`. -/
  susceptible_zero : S 0 = S₀
  /-- The initial infected population is `I₀`. -/
  infected_zero : I 0 = I₀
  /-- `S` is absolutely continuous on `[0, T]` for every `T ≥ 0`. -/
  absolutelyContinuous_susceptible :
    ∀ T, 0 ≤ T → AbsolutelyContinuousOnInterval S 0 T
  /-- `I` is absolutely continuous on `[0, T]` for every `T ≥ 0`. -/
  absolutelyContinuous_infected :
    ∀ T, 0 ≤ T → AbsolutelyContinuousOnInterval I 0 T
  /-- `F(S, I) I` is absolutely continuous on `[0, T]` for every `T ≥ 0`. -/
  absolutelyContinuous_flux : ∀ T, 0 ≤ T →
    AbsolutelyContinuousOnInterval (fun t => netRate β γ (S t) (I t) * I t) 0 T
  /-- At almost every `t ≥ 0`, `I' = F(S, I) I` and `M S' = -(1 - α) (F(S, I) I)' - α F(S, I) I`. -/
  hasDerivAt : ∀ᵐ t ∂(volume.restrict (Ici 0)),
    HasDerivAt I (netRate β γ (S t) (I t) * I t) t ∧
      ∃ s w : ℝ, HasDerivAt S s t ∧
        HasDerivAt (fun τ => netRate β γ (S τ) (I τ) * I τ) w t ∧
        M * s = -(1 - α) * w - α * (netRate β γ (S t) (I t) * I t)

/-- **Solution of the scalar equation.** `I` solves `I' = f(I)`, `I(0) = I₀`, for `t ≥ 0`, where
`f(x) = (β - γ - β x / (g(x) + x)) x` is the reduced vector field, with
`g(x) = (-B x + P / 2 + √((B x - P / 2)² - C x² + M P x)) / M`, `B = (α + M + (1 - α) (β - γ)) / 2`
and `C = M (α - (1 - α) γ)`, for the value `P` of the quantity `P(S, I)`; by Lean's conventions
`√y = 0` for `y < 0` and `x / 0 = 0`, the quotient is `0` where `g(x) + x = 0`. Here `I` is
absolutely continuous on `[0, T]` for every `T ≥ 0` and the equation holds at almost every
`t ≥ 0`, with a two-sided derivative.

Source: Balzotti, D'Ovidio, Lai and Loreti (2021), arXiv:2107.02877, equation (17). -/
structure IsReducedSolution (M α β γ P I₀ : ℝ) (I : ℝ → ℝ) : Prop where
  /-- The initial infected population is `I₀`. -/
  infected_zero : I 0 = I₀
  /-- `I` is absolutely continuous on `[0, T]` for every `T ≥ 0`. -/
  absolutelyContinuous : ∀ T, 0 ≤ T → AbsolutelyContinuousOnInterval I 0 T
  /-- `I' = f(I)` at almost every `t ≥ 0`. -/
  hasDerivAt : ∀ᵐ t ∂(volume.restrict (Ici 0)), HasDerivAt I (reducedField M α β γ P (I t)) t

namespace Assumptions

variable {M α β γ S₀ I₀ : ℝ}

/-- Under the standing assumptions (`α < 1`, `β > 0`, `γ > 0`, `S₀ ≥ 0`, `I₀ ≥ 0`, `S₀ + I₀ > 0`,
`γ < α / (1 - α)` and `α ≤ M`), the order is positive: `α > 0`. -/
theorem order_pos (h : Assumptions M α β γ S₀ I₀) : 0 < α := by
  have h1 : 0 < 1 - α := by linarith [h.order_lt_one]
  have h2 := h.recovery_lt
  rw [lt_div_iff₀ h1] at h2
  nlinarith [mul_pos h.recovery_pos h1]

/-- Under the standing assumptions (`α < 1`, `β > 0`, `γ > 0`, `S₀ ≥ 0`, `I₀ ≥ 0`, `S₀ + I₀ > 0`,
`γ < α / (1 - α)` and `α ≤ M`), the scaling factor is positive: `M > 0`. -/
theorem scaling_pos (h : Assumptions M α β γ S₀ I₀) : 0 < M :=
  h.order_pos.trans_le h.order_le_scaling

/-- Under the standing assumptions (`α < 1`, `β > 0`, `γ > 0`, `S₀ ≥ 0`, `I₀ ≥ 0`, `S₀ + I₀ > 0`,
`γ < α / (1 - α)` and `α ≤ M`), the quantity `P(S, I)` is positive at the initial data:
`M S₀ + α I₀ + (1 - α) (β - γ - β I₀ / (S₀ + I₀)) I₀ > 0`. -/
theorem conservedQuantity_pos (h : Assumptions M α β γ S₀ I₀) :
    0 < conservedQuantity M α β γ S₀ I₀ := by
  have hN := h.total_pos
  have h1 : 0 < 1 - α := by linarith [h.order_lt_one]
  have hc : 0 < α - (1 - α) * γ := by
    have h2 := h.recovery_lt
    rw [lt_div_iff₀ h1] at h2
    linarith
  have hq : 0 ≤ β * S₀ / (S₀ + I₀) :=
    div_nonneg (mul_nonneg h.infection_pos.le h.susceptible_nonneg) hN.le
  have hrw : β - γ - β * I₀ / (S₀ + I₀) = β * S₀ / (S₀ + I₀) - γ := by
    field_simp
    ring
  have hqI : 0 ≤ (1 - α) * (β * S₀ / (S₀ + I₀)) * I₀ :=
    mul_nonneg (mul_nonneg h1.le hq) h.infected_nonneg
  unfold conservedQuantity
  rw [hrw]
  rcases h.susceptible_nonneg.lt_or_eq with hS | hS
  · nlinarith [mul_pos h.scaling_pos hS, mul_nonneg hc.le h.infected_nonneg]
  · subst hS
    have hI : 0 < I₀ := by linarith
    nlinarith [mul_pos hc hI]

/-- **Positivity of the endemic level.** Under the standing assumptions (`α < 1`, `β > 0`, `γ > 0`,
`S₀ ≥ 0`, `I₀ ≥ 0`, `S₀ + I₀ > 0`, `γ < α / (1 - α)` and `α ≤ M`), if `β / γ > 1`, then
`E = (β - γ) P_α / (α (β - γ) + M γ) > 0`, where
`P_α = M S₀ + α I₀ + (1 - α) (β - γ - β I₀ / (S₀ + I₀)) I₀`.

Source: Balzotti, D'Ovidio, Lai and Loreti (2021), arXiv:2107.02877, Proposition 1. -/
theorem endemicLevel_pos (h : Assumptions M α β γ S₀ I₀) (hR : 1 < β / γ) :
    0 < endemicLevel M α β γ (conservedQuantity M α β γ S₀ I₀) := by
  have hβγ : 0 < β - γ := by
    rw [one_lt_div h.recovery_pos] at hR
    linarith
  unfold endemicLevel
  exact div_pos (mul_pos hβγ h.conservedQuantity_pos)
    (add_pos (mul_pos h.order_pos hβγ) (mul_pos h.scaling_pos h.recovery_pos))

end Assumptions

/-- **An algebraic identity for the endemic level.** For `β ≠ γ`,
`γ / (β - γ) · E = γ P / (α (β - γ) + M γ)`,
where `E = (β - γ) P / (α (β - γ) + M γ)` is the endemic level; both sides are `0` when
`α (β - γ) + M γ = 0`, by Lean's convention `x / 0 = 0`.

Source: Balzotti, D'Ovidio, Lai and Loreti (2021), arXiv:2107.02877, Proposition 1. -/
theorem div_mul_endemicLevel {M α β γ : ℝ} (P : ℝ) (hβγ : β ≠ γ) :
    γ / (β - γ) * endemicLevel M α β γ P = γ * P / (α * (β - γ) + M * γ) := by
  have h : β - γ ≠ 0 := sub_ne_zero.mpr hβγ
  unfold endemicLevel
  by_cases hD : α * (β - γ) + M * γ = 0
  · simp [hD]
  · field_simp

/-- **The case `α = 1`.** Let `g(x) = (-B x + P / 2 + √((B x - P / 2)² - C x² + M P x)) / M`, with
`B = (α + M + (1 - α) (β - γ)) / 2`, `C = M (α - (1 - α) γ)` and
`P = M S₀ + α I₀ + (1 - α) (β - γ - β I₀ / (S₀ + I₀)) I₀`. For `α = 1` and the scaling factor
`M(1) = 1`, if `N = S₀ + I₀ ≥ 0`, then `g(x) = N - x` for every real `x`; so `S = g(I)` reads
`S = N - I`.

Source: Balzotti, D'Ovidio, Lai and Loreti (2021), arXiv:2107.02877, proof of Theorem 2. -/
theorem susceptibleOfInfected_one (β γ : ℝ) {S₀ I₀ : ℝ} (hN : 0 ≤ S₀ + I₀) (x : ℝ) :
    susceptibleOfInfected 1 1 β γ (conservedQuantity 1 1 β γ S₀ I₀) x = S₀ + I₀ - x := by
  have hP : conservedQuantity 1 1 β γ S₀ I₀ = S₀ + I₀ := by
    simp [conservedQuantity]
  rw [hP]
  unfold susceptibleOfInfected
  have hsq : ((1 + 1 + (1 - 1) * (β - γ)) / 2 * x - (S₀ + I₀) / 2) ^ 2 -
      1 * (1 - (1 - 1) * γ) * x ^ 2 + 1 * (S₀ + I₀) * x = ((S₀ + I₀) / 2) ^ 2 := by
    ring
  simp only [hsq, Real.sqrt_sq (by linarith : (0 : ℝ) ≤ (S₀ + I₀) / 2)]
  ring

/-- **The Caputo–Fabrizio system at `t = 0`.** Every solution of the Caputo–Fabrizio system has
`F(S₀, I₀) I₀ = 0`, where `F(S, I) = β S / (S + I) - γ` (`-γ` where `S + I = 0`, by Lean's
convention `x / 0 = 0`): the Caputo–Fabrizio derivative vanishes at its lower terminal `t = 0`, so
the fractional equation at `t = 0` reads `0 = -F(S₀, I₀) I₀`.

Source: derived here from the definitions, for the system (12) of Balzotti, D'Ovidio, Lai and
Loreti (2021), arXiv:2107.02877. -/
theorem IsCaputoFabrizioSolution.netRate_mul_eq_zero {M α β γ S₀ I₀ : ℝ} {S I : ℝ → ℝ}
    (h : IsCaputoFabrizioSolution M α β γ S₀ I₀ S I) : netRate β γ S₀ I₀ * I₀ = 0 := by
  have h0 := h.caputoFabrizioDeriv_susceptible 0 le_rfl
  rw [caputoFabrizioDeriv_self, h.susceptible_zero, h.infected_zero] at h0
  linarith

end Domains.Biology.Epidemiology.CaputoFabrizioSIS
