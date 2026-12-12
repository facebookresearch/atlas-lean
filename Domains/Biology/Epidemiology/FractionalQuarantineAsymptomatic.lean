/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import MathlibExt.Analysis.Calculus.CaputoDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import MathlibExt.LinearAlgebra.Matrix.SpectralRadiusMulComm

/-!
# Fractional quarantine model with asymptomatic carriers

Babaei, Ahmadi, Jafari and Liya model a respiratory epidemic by a Caputo system of order
`0 < α ≤ 1`. The population is split into susceptible `S`, symptomatic infected `I`, asymptomatic
infected `A`, quarantined susceptible `S_q`, quarantined exposed `E_q`, hospitalized (isolated
infected) `H` and recovered `R` individuals. A fraction `q` of contacts is traced and quarantined,
`c` is the contact rate, `β` the transmission probability per contact, `θ` the relative
infectiousness of asymptomatic carriers and `ρ` the probability of developing symptoms. With every
rate raised to the power `α`, the model (`field`) is

  `D^α S = Λ - (c^α β^α (1 - q) + c^α q) (I + θ^α A) S + λ^α S_q - μ^α S`,
  `D^α I = β^α c^α ρ^α (1 - q) S (I + θ^α A) - η I`,
  `D^α A = β^α c^α (1 - ρ^α) (1 - q) S (I + θ^α A) - ξ A`,
  `D^α S_q = (1 - β^α) c^α q S (I + θ^α A) - (λ^α + μ^α) S_q`,
  `D^α E_q = β^α c^α q S (I + θ^α A) - (δ_q^α + α_E^α) E_q`,
  `D^α H = δ_I^α I + δ_q^α E_q - (α_A^α + γ_H^α) H`,
  `D^α R = γ_I^α I + γ_A^α A + γ_H^α H - α_R^α R`,

with the exit rates `η = δ_I^α + γ_I^α + α_I^α` of `I` and `ξ = γ_A^α + α_A^α` of `A`. Here `D^α`
is the Caputo derivative with lower terminal `0` (`MetaMathlibExt.HasCaputoDerivAt`), and the
source's release rate `λ` is written `ℓ`, as `λ` is a keyword of Lean.

The disease-free equilibrium, the equilibrium with `I = A = E_q = H = 0`, is
`E₀ = (Λ / μ^α, 0, 0, 0, 0, 0, 0)` (`field_eq_zero_and_iff_eq_dfe`). On the infected compartments
`(I, A, E_q, H)` the infected rates split as `ℱ - 𝒱` (`field_infected`) into new infections and
other transfers, whose Jacobians at `E₀` are the source's matrices `F` and `V`
(`hasFDerivAt_newInfections`, `hasFDerivAt_transfers`), and the spectral radius of the
next-generation matrix `F V⁻¹` is

  `R₀ = ψ (ρ^α / η + θ^α (1 - ρ^α) / ξ)`,   `ψ = β^α c^α (1 - q) Λ / μ^α`

(`nextGenerationMatrix_R0`). Quarantine enters only through the factor `1 - q`
(`R0_eq_one_sub_q_mul`), so `R₀` is linear in the traced fraction and strictly decreasing in it
(`strictAnti_R0`), and `R₀ < 1` iff `q > 1 - 1 / R₀|_{q = 0}` (`R0_lt_one_iff`).

For the sub-model with `q = 0` (so `S_q = E_q = 0`) and `0 < ρ < 1`, a positive endemic equilibrium
exists iff `R₀ > 1`, it is unique, and
`S* = Λ / (μ^α R₀)`, `I* = Λ ρ^α / η (1 - 1 / R₀)`, `A* = Λ (1 - ρ^α) / ξ (1 - 1 / R₀)`
(`endemic_equilibrium`).

The positive invariance of the nonnegative orthant, the existence and uniqueness of solutions,
and the local asymptotic stability of `E₀` when `R₀ < 1` are recorded in
`WantedExt.Biology.Epidemiology.FractionalQuarantineAsymptomaticWanted`.

## Main definitions

* `Parameters`, `Parameters.IsAdmissible`: the parameters and their standing hypotheses.
* `field`: the right-hand side of the model; `IsSolution`: its solutions on `[0, ∞)`.
* `IsLocallyAsymptoticallyStable`: local asymptotic stability of a state for those solutions.
* `dfe`: the disease-free equilibrium `E₀`.
* `Parameters.R0`: the basic reproduction number.
* `newInfectionMatrix`, `transferMatrix`: the matrices `F` and `V` at `E₀`.
* `IsEndemicEquilibrium`: positive endemic equilibria of the sub-model without quarantine.

## Main results

* `field_eq_zero_and_iff_eq_dfe`: `E₀` is the disease-free equilibrium.
* `nextGenerationMatrix_R0`: the spectral radius of `F V⁻¹` is `R₀`.
* `R0_eq_one_sub_q_mul`, `strictAnti_R0`, `R0_lt_one_iff`: the dependence of `R₀` on `q`.
* `endemic_equilibrium`: existence iff `R₀ > 1`, uniqueness and formulas of the endemic
  equilibrium without quarantine.

## References

* A. Babaei, M. Ahmadi, H. Jafari and A. Liya, *A mathematical model to examine the effect of
  quarantine on the spread of coronavirus*, Chaos, Solitons and Fractals 142 (2021) 110418,
  <https://doi.org/10.1016/j.chaos.2020.110418>: the model (3), the matrices `F` and `V` with the
  reproduction number (5), the sub-model (10) and its equilibrium system (11), Theorem 3, (22)
  and the formulas for `S*` and `A*` that follow it in the proof of Theorem 3.
* P. van den Driessche and J. Watmough, *Reproduction numbers and sub-threshold endemic
  equilibria for compartmental models of disease transmission*, Math. Biosci. 180 (2002) 29–48.
-/

@[expose] public noncomputable section

open Matrix Filter Set
open scoped Topology

namespace Domains.Biology.Epidemiology.FractionalQuarantineAsymptomatic

open MetaMathlibExt MathlibExt.Biology.Epidemiology

/-! ### The model -/

/-- **Parameters of the fractional quarantine model**, with no sign assumptions: the order `α` of
the Caputo derivative, the recruitment rate `Λ`, the contact rate `c`, the transmission
probability `β` per contact, the traced fraction `q` of contacts, the relative infectiousness `θ`
of asymptomatic carriers, the probability `ρ` of developing symptoms, the release rate `ℓ` of
quarantined susceptible individuals (the source's `λ`), the natural death rate `μ`, the
hospitalization rates `δI` of symptomatic and `δq` of quarantined exposed individuals, the
recovery rates `γI`, `γA` and `γH` of symptomatic, asymptomatic and hospitalized individuals, and
the removal rates `αI`, `αA`, `αE` and `αR` of the compartments `I`, `A`, `E_q` and `R` (the source
also removes hospitalized individuals at the rate `αA`).

Source: A. Babaei, M. Ahmadi, H. Jafari and A. Liya, Chaos, Solitons and Fractals 142 (2021)
110418, Section 2, the parameters of the model (2). -/
structure Parameters where
  /-- Order of the Caputo derivative. -/
  α : ℝ
  /-- Recruitment rate. -/
  Λ : ℝ
  /-- Contact rate. -/
  c : ℝ
  /-- Transmission probability per contact. -/
  β : ℝ
  /-- Fraction of contacts that are traced and quarantined. -/
  q : ℝ
  /-- Infectiousness of asymptomatic carriers relative to symptomatic cases. -/
  θ : ℝ
  /-- Probability of developing symptoms. -/
  ρ : ℝ
  /-- Release rate of quarantined susceptible individuals (the source's `λ`). -/
  ℓ : ℝ
  /-- Natural death rate. -/
  μ : ℝ
  /-- Hospitalization rate of symptomatic cases. -/
  δI : ℝ
  /-- Recovery rate of symptomatic cases. -/
  γI : ℝ
  /-- Removal rate of symptomatic cases. -/
  αI : ℝ
  /-- Recovery rate of asymptomatic carriers. -/
  γA : ℝ
  /-- Removal rate of asymptomatic carriers and of hospitalized individuals. -/
  αA : ℝ
  /-- Hospitalization rate of quarantined exposed individuals. -/
  δq : ℝ
  /-- Removal rate of quarantined exposed individuals. -/
  αE : ℝ
  /-- Recovery rate of hospitalized individuals. -/
  γH : ℝ
  /-- Removal rate of recovered individuals. -/
  αR : ℝ

/-- **Standing hypotheses of the fractional quarantine model**: the order satisfies `0 < α ≤ 1`,
the traced fraction satisfies `q ∈ [0, 1]`, the probabilities `β` and `ρ` lie in `(0, 1]`, and all
other parameters are positive.

Source: Babaei et al., Chaos, Solitons and Fractals 142 (2021) 110418: Section 2 takes `β` and `ρ`
as probabilities and uses Lemma 1 for `0 < α ≤ 1`, and Fig. 1 takes `0 ≤ q ≤ 1`; the rates are
taken positive, as on the page. -/
structure Parameters.IsAdmissible (p : Parameters) : Prop where
  α_pos : 0 < p.α
  α_le_one : p.α ≤ 1
  Λ_pos : 0 < p.Λ
  c_pos : 0 < p.c
  β_pos : 0 < p.β
  β_le_one : p.β ≤ 1
  q_nonneg : 0 ≤ p.q
  q_le_one : p.q ≤ 1
  θ_pos : 0 < p.θ
  ρ_pos : 0 < p.ρ
  ρ_le_one : p.ρ ≤ 1
  ℓ_pos : 0 < p.ℓ
  μ_pos : 0 < p.μ
  δI_pos : 0 < p.δI
  γI_pos : 0 < p.γI
  αI_pos : 0 < p.αI
  γA_pos : 0 < p.γA
  αA_pos : 0 < p.αA
  δq_pos : 0 < p.δq
  αE_pos : 0 < p.αE
  γH_pos : 0 < p.γH
  αR_pos : 0 < p.αR

/-- The exit rate `η = δ_I^α + γ_I^α + α_I^α` of symptomatic cases.

Source: Babaei et al., Chaos, Solitons and Fractals 142 (2021) 110418, (5). -/
def Parameters.η (p : Parameters) : ℝ :=
  p.δI ^ p.α + p.γI ^ p.α + p.αI ^ p.α

/-- The exit rate `ξ = γ_A^α + α_A^α` of asymptomatic carriers.

Source: Babaei et al., Chaos, Solitons and Fractals 142 (2021) 110418, (5). -/
def Parameters.ξ (p : Parameters) : ℝ :=
  p.γA ^ p.α + p.αA ^ p.α

/-- **Right-hand side of the fractional quarantine model.** For the state
`x = (S, I, A, S_q, E_q, H, R)` (`x 0 = S` susceptible, `x 1 = I` symptomatic infected,
`x 2 = A` asymptomatic infected, `x 3 = S_q` quarantined susceptible, `x 4 = E_q` quarantined
exposed, `x 5 = H` hospitalized, `x 6 = R` recovered), the right-hand side of

  `D^α S = Λ - (c^α β^α (1 - q) + c^α q) (I + θ^α A) S + ℓ^α S_q - μ^α S`,
  `D^α I = β^α c^α ρ^α (1 - q) S (I + θ^α A) - η I`,
  `D^α A = β^α c^α (1 - ρ^α) (1 - q) S (I + θ^α A) - ξ A`,
  `D^α S_q = (1 - β^α) c^α q S (I + θ^α A) - (ℓ^α + μ^α) S_q`,
  `D^α E_q = β^α c^α q S (I + θ^α A) - (δ_q^α + α_E^α) E_q`,
  `D^α H = δ_I^α I + δ_q^α E_q - (α_A^α + γ_H^α) H`,
  `D^α R = γ_I^α I + γ_A^α A + γ_H^α H - α_R^α R`,

with `η = δ_I^α + γ_I^α + α_I^α` and `ξ = γ_A^α + α_A^α`. Powers are real powers.

Source: Babaei et al., Chaos, Solitons and Fractals 142 (2021) 110418, the system (3) (the source
writes `λ` for `ℓ`). -/
def field (p : Parameters) (x : Fin 7 → ℝ) : Fin 7 → ℝ :=
  ![p.Λ - (p.c ^ p.α * p.β ^ p.α * (1 - p.q) + p.c ^ p.α * p.q) * (x 1 + p.θ ^ p.α * x 2) * x 0 +
      p.ℓ ^ p.α * x 3 - p.μ ^ p.α * x 0,
    p.β ^ p.α * p.c ^ p.α * p.ρ ^ p.α * (1 - p.q) * x 0 * (x 1 + p.θ ^ p.α * x 2) - p.η * x 1,
    p.β ^ p.α * p.c ^ p.α * (1 - p.ρ ^ p.α) * (1 - p.q) * x 0 * (x 1 + p.θ ^ p.α * x 2) -
      p.ξ * x 2,
    (1 - p.β ^ p.α) * p.c ^ p.α * p.q * x 0 * (x 1 + p.θ ^ p.α * x 2) -
      (p.ℓ ^ p.α + p.μ ^ p.α) * x 3,
    p.β ^ p.α * p.c ^ p.α * p.q * x 0 * (x 1 + p.θ ^ p.α * x 2) -
      (p.δq ^ p.α + p.αE ^ p.α) * x 4,
    p.δI ^ p.α * x 1 + p.δq ^ p.α * x 4 - (p.αA ^ p.α + p.γH ^ p.α) * x 5,
    p.γI ^ p.α * x 1 + p.γA ^ p.α * x 2 + p.γH ^ p.α * x 5 - p.αR ^ p.α * x 6]

/-- **Solutions of the fractional quarantine model** on `[0, ∞)`: `x` is continuous on `[0, ∞)`
and, at every `t > 0`, each component `s ↦ x s i` has Caputo derivative of order `α` with lower
terminal `0` (`HasCaputoDerivAt`) equal to `field p (x t) i`. Values at negative times are not
constrained.

Source: Babaei et al., Chaos, Solitons and Fractals 142 (2021) 110418, the Caputo derivative (1)
and the system (3). -/
def IsSolution (p : Parameters) (x : ℝ → Fin 7 → ℝ) : Prop :=
  ContinuousOn x (Ici 0) ∧
    ∀ t, 0 < t → ∀ i, HasCaputoDerivAt p.α (fun s => x s i) (field p (x t) i) t

/-- **Local asymptotic stability** of a state `e` for the solutions of the fractional quarantine
model (`IsSolution`): for every `ε > 0` there is `δ > 0` such that every solution with
`dist (x 0) e < δ` satisfies `dist (x t) e < ε` for all `t ≥ 0`, and there is `δ > 0` such that
every solution with `dist (x 0) e < δ` tends to `e` as `t → ∞`. The distance is the sup distance
of `Fin 7 → ℝ`. -/
def IsLocallyAsymptoticallyStable (p : Parameters) (e : Fin 7 → ℝ) : Prop :=
  (∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → Fin 7 → ℝ, IsSolution p x → dist (x 0) e < δ →
      ∀ t, 0 ≤ t → dist (x t) e < ε) ∧
    ∃ δ > 0, ∀ x : ℝ → Fin 7 → ℝ, IsSolution p x → dist (x 0) e < δ → Tendsto x atTop (𝓝 e)

/-- The **disease-free equilibrium** `E₀ = (Λ / μ^α, 0, 0, 0, 0, 0, 0)`.

Source: Babaei et al., Chaos, Solitons and Fractals 142 (2021) 110418, Section 2.1. -/
def dfe (p : Parameters) : Fin 7 → ℝ :=
  ![p.Λ / p.μ ^ p.α, 0, 0, 0, 0, 0, 0]

/-- The factor `ψ = β^α c^α (1 - q) Λ / μ^α` of the basic reproduction number.

Source: Babaei et al., Chaos, Solitons and Fractals 142 (2021) 110418, (5). -/
def Parameters.ψ (p : Parameters) : ℝ :=
  p.β ^ p.α * p.c ^ p.α * (1 - p.q) * p.Λ / p.μ ^ p.α

/-- The **basic reproduction number** `R₀ = ψ (ρ^α / η + θ^α (1 - ρ^α) / ξ)` of the fractional
quarantine model, with `ψ = β^α c^α (1 - q) Λ / μ^α`, `η = δ_I^α + γ_I^α + α_I^α` and
`ξ = γ_A^α + α_A^α`. Lean's convention `a / 0 = 0` applies.

Source: Babaei et al., Chaos, Solitons and Fractals 142 (2021) 110418, (5), written there as
`ψ (η θ^α - η θ^α ρ^α + ξ ρ^α) / (ξ η)`. -/
def Parameters.R0 (p : Parameters) : ℝ :=
  p.ψ * (p.ρ ^ p.α / p.η + p.θ ^ p.α * (1 - p.ρ ^ p.α) / p.ξ)

/-! ### The next-generation split -/

/-- The new-infection rates `ℱ` of the infected compartments `(I, A, E_q, H) = (y 0, y 1, y 2, y 3)`
at the susceptible level `S`: with the incidence `S (I + θ^α A)`, symptomatic, asymptomatic and
quarantined exposed infections appear at the rates `β^α c^α ρ^α (1 - q)`,
`β^α c^α (1 - ρ^α) (1 - q)` and `β^α c^α q` times the incidence, and none enter `H` directly. -/
def newInfections (p : Parameters) (S : ℝ) (y : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![p.β ^ p.α * p.c ^ p.α * p.ρ ^ p.α * (1 - p.q) * S * (y 0 + p.θ ^ p.α * y 1),
    p.β ^ p.α * p.c ^ p.α * (1 - p.ρ ^ p.α) * (1 - p.q) * S * (y 0 + p.θ ^ p.α * y 1),
    p.β ^ p.α * p.c ^ p.α * p.q * S * (y 0 + p.θ ^ p.α * y 1), 0]

/-- The other transfers `𝒱 = (η I, ξ A, (δ_q^α + α_E^α) E_q, -δ_I^α I - δ_q^α E_q +
(α_A^α + γ_H^α) H)` out of (and, for `H`, into) the infected compartments
`(I, A, E_q, H) = (y 0, y 1, y 2, y 3)`. -/
def transfers (p : Parameters) (y : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![p.η * y 0, p.ξ * y 1, (p.δq ^ p.α + p.αE ^ p.α) * y 2,
    -(p.δI ^ p.α * y 0) - p.δq ^ p.α * y 2 + (p.αA ^ p.α + p.γH ^ p.α) * y 3]

/-- The **new-infection matrix** `F`: the Jacobian of `ℱ` in `(I, A, E_q, H)` at `E₀`, where the
susceptible level is `S₀ = Λ / μ^α` (`hasFDerivAt_newInfections`).

Source: Babaei et al., Chaos, Solitons and Fractals 142 (2021) 110418, the matrix `F` of
Section 2.1 at `S = Λ / μ^α`. -/
def newInfectionMatrix (p : Parameters) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![p.β ^ p.α * p.c ^ p.α * p.ρ ^ p.α * (1 - p.q) * (p.Λ / p.μ ^ p.α),
      p.β ^ p.α * p.c ^ p.α * p.ρ ^ p.α * (1 - p.q) * p.θ ^ p.α * (p.Λ / p.μ ^ p.α), 0, 0;
    p.β ^ p.α * p.c ^ p.α * (1 - p.ρ ^ p.α) * (1 - p.q) * (p.Λ / p.μ ^ p.α),
      p.β ^ p.α * p.c ^ p.α * (1 - p.ρ ^ p.α) * (1 - p.q) * p.θ ^ p.α * (p.Λ / p.μ ^ p.α), 0, 0;
    p.β ^ p.α * p.c ^ p.α * p.q * (p.Λ / p.μ ^ p.α),
      p.β ^ p.α * p.c ^ p.α * p.q * p.θ ^ p.α * (p.Λ / p.μ ^ p.α), 0, 0;
    0, 0, 0, 0]

/-- The **transfer matrix** `V`: the Jacobian of `𝒱` in `(I, A, E_q, H)`, which is linear
(`hasFDerivAt_transfers`).

Source: Babaei et al., Chaos, Solitons and Fractals 142 (2021) 110418, the matrix `V` of
Section 2.1. -/
def transferMatrix (p : Parameters) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![p.η, 0, 0, 0;
    0, p.ξ, 0, 0;
    0, 0, p.δq ^ p.α + p.αE ^ p.α, 0;
    -(p.δI ^ p.α), 0, -(p.δq ^ p.α), p.αA ^ p.α + p.γH ^ p.α]

/-- A **positive endemic equilibrium of the sub-model without quarantine**: an equilibrium `x` of
the model with no quarantined individuals, `x 3 = S_q = 0` and `x 4 = E_q = 0`, whose remaining
compartments `S`, `I`, `A`, `H` and `R` are positive. With `q = 0` these are the positive
equilibria of the source's sub-model (10).

Source: Babaei et al., Chaos, Solitons and Fractals 142 (2021) 110418, Section 3, the sub-model
(10) and its equilibrium system (11). -/
def IsEndemicEquilibrium (p : Parameters) (x : Fin 7 → ℝ) : Prop :=
  field p x = 0 ∧ x 3 = 0 ∧ x 4 = 0 ∧ 0 < x 0 ∧ 0 < x 1 ∧ 0 < x 2 ∧ 0 < x 5 ∧ 0 < x 6

/-! ### Proofs -/

section Proofs

variable {p : Parameters}

namespace Parameters.IsAdmissible

variable (hp : p.IsAdmissible)
include hp

theorem η_pos : 0 < p.η := by
  have := hp.δI_pos; have := hp.γI_pos; have := hp.αI_pos
  unfold Parameters.η
  positivity

theorem ξ_pos : 0 < p.ξ := by
  have := hp.γA_pos; have := hp.αA_pos
  unfold Parameters.ξ
  positivity

theorem ρ_rpow_pos : 0 < p.ρ ^ p.α := Real.rpow_pos_of_pos hp.ρ_pos p.α

theorem ρ_rpow_le_one : p.ρ ^ p.α ≤ 1 :=
  Real.rpow_le_one hp.ρ_pos.le hp.ρ_le_one hp.α_pos.le

theorem μ_rpow_pos : 0 < p.μ ^ p.α := Real.rpow_pos_of_pos hp.μ_pos p.α

end Parameters.IsAdmissible

-- The infected components of the right-hand side are `ℱ - 𝒱`, with `ℱ` at the susceptible
-- level `S = x 0` and `(I, A, E_q, H) = (x 1, x 2, x 4, x 5)`.
theorem field_infected (p : Parameters) (x : Fin 7 → ℝ) :
    field p x 1 = newInfections p (x 0) ![x 1, x 2, x 4, x 5] 0 -
        transfers p ![x 1, x 2, x 4, x 5] 0 ∧
      field p x 2 = newInfections p (x 0) ![x 1, x 2, x 4, x 5] 1 -
        transfers p ![x 1, x 2, x 4, x 5] 1 ∧
      field p x 4 = newInfections p (x 0) ![x 1, x 2, x 4, x 5] 2 -
        transfers p ![x 1, x 2, x 4, x 5] 2 ∧
      field p x 5 = newInfections p (x 0) ![x 1, x 2, x 4, x 5] 3 -
        transfers p ![x 1, x 2, x 4, x 5] 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [field, newInfections, transfers, Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one]
  · simp only [field, newInfections, transfers, Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one]
  · simp only [field, newInfections, transfers, Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one]
  · simp only [field, newInfections, transfers, Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    ring

-- `F` is the Jacobian of `ℱ` in `(I, A, E_q, H)` at the susceptible level `S₀ = Λ / μ^α` of `E₀`
-- (`ℱ` is linear in `(I, A, E_q, H)` at a fixed susceptible level).
theorem hasFDerivAt_newInfections (p : Parameters) :
    HasFDerivAt (newInfections p (p.Λ / p.μ ^ p.α))
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (newInfectionMatrix p))) 0 := by
  have : newInfections p (p.Λ / p.μ ^ p.α) =
      ⇑(LinearMap.toContinuousLinearMap (Matrix.toLin' (newInfectionMatrix p))) := by
    funext y i
    fin_cases i <;>
      simp [newInfections, newInfectionMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;>
      ring
  rw [this]
  exact ContinuousLinearMap.hasFDerivAt _

-- `V` is the Jacobian of `𝒱`, which is linear.
theorem hasFDerivAt_transfers (p : Parameters) :
    HasFDerivAt (transfers p)
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (transferMatrix p))) 0 := by
  have : transfers p = ⇑(LinearMap.toContinuousLinearMap (Matrix.toLin' (transferMatrix p))) := by
    funext y i
    fin_cases i
    · simp [transfers, transferMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    · simp [transfers, transferMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    · simp [transfers, transferMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    · simp [transfers, transferMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      ring
  rw [this]
  exact ContinuousLinearMap.hasFDerivAt _

/-- **The disease-free equilibrium.** For admissible parameters, the equilibria of the
fractional quarantine model with no infected individuals, `I = A = E_q = H = 0`, are exactly
`E₀ = (Λ / μ^α, 0, 0, 0, 0, 0, 0)`.

Source: Babaei et al., Chaos, Solitons and Fractals 142 (2021) 110418, Section 2.1. -/
theorem field_eq_zero_and_iff_eq_dfe (hp : p.IsAdmissible) (x : Fin 7 → ℝ) :
    (field p x = 0 ∧ x 1 = 0 ∧ x 2 = 0 ∧ x 4 = 0 ∧ x 5 = 0) ↔ x = dfe p := by
  have hμ := hp.μ_rpow_pos
  have hℓ := Real.rpow_pos_of_pos hp.ℓ_pos p.α
  have hR := Real.rpow_pos_of_pos hp.αR_pos p.α
  constructor
  · rintro ⟨h, h1, h2, h4, h5⟩
    have e0 := congrFun h 0
    have e3 := congrFun h 3
    have e6 := congrFun h 6
    simp only [field, h1, h2, h4, h5, Matrix.cons_val, Matrix.cons_val_zero, Pi.zero_apply]
      at e0 e3 e6
    have x3 : x 3 = 0 := by nlinarith
    have x6 : x 6 = 0 := by nlinarith
    have x0 : x 0 = p.Λ / p.μ ^ p.α := by
      rw [eq_div_iff hμ.ne']
      rw [x3] at e0
      linarith
    funext i
    fin_cases i <;> simp [dfe, x0, h1, h2, x3, h4, h5, x6]
  · rintro rfl
    refine ⟨?_, by simp [dfe], by simp [dfe], by simp [dfe], by simp [dfe]⟩
    funext i
    fin_cases i <;> simp [field, dfe]
    field_simp
    ring

/-! #### The basic reproduction number -/

-- The inverse of the transfer matrix `V`.
private def transferInv (p : Parameters) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1 / p.η, 0, 0, 0;
    0, 1 / p.ξ, 0, 0;
    0, 0, 1 / (p.δq ^ p.α + p.αE ^ p.α), 0;
    p.δI ^ p.α / (p.η * (p.αA ^ p.α + p.γH ^ p.α)), 0,
      p.δq ^ p.α / ((p.δq ^ p.α + p.αE ^ p.α) * (p.αA ^ p.α + p.γH ^ p.α)),
      1 / (p.αA ^ p.α + p.γH ^ p.α)]

private theorem transferMatrix_inv (hp : p.IsAdmissible) :
    (transferMatrix p)⁻¹ = transferInv p := by
  have hη := hp.η_pos.ne'
  have hξ := hp.ξ_pos.ne'
  have ha : p.δq ^ p.α + p.αE ^ p.α ≠ 0 :=
    (add_pos (Real.rpow_pos_of_pos hp.δq_pos _) (Real.rpow_pos_of_pos hp.αE_pos _)).ne'
  have hb : p.αA ^ p.α + p.γH ^ p.α ≠ 0 :=
    (add_pos (Real.rpow_pos_of_pos hp.αA_pos _) (Real.rpow_pos_of_pos hp.γH_pos _)).ne'
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [transferMatrix, transferInv, Matrix.mul_apply, Fin.sum_univ_four] <;>
    field_simp <;>
    ring

-- `F` is the outer product of the new-infection profile `u` and the infectiousness weights
-- `v = (1, θ^α, 0, 0)`.
private theorem newInfectionMatrix_eq_vecMulVec (p : Parameters) :
    newInfectionMatrix p = Matrix.vecMulVec
      ![p.β ^ p.α * p.c ^ p.α * p.ρ ^ p.α * (1 - p.q) * (p.Λ / p.μ ^ p.α),
        p.β ^ p.α * p.c ^ p.α * (1 - p.ρ ^ p.α) * (1 - p.q) * (p.Λ / p.μ ^ p.α),
        p.β ^ p.α * p.c ^ p.α * p.q * (p.Λ / p.μ ^ p.α), 0]
      ![1, p.θ ^ p.α, 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [newInfectionMatrix, Matrix.vecMulVec] <;> ring

-- For an outer product `F = u vᵀ` with `(vᵀ V⁻¹) u ≥ 0`, the spectral radius of `F V⁻¹` is
-- `(vᵀ V⁻¹) u`.
private theorem R0_vecMulVec {ι : Type*} [Fintype ι] [DecidableEq ι] (u v : ι → ℝ)
    (V : Matrix ι ι ℝ) (h : 0 ≤ (v ᵥ* V⁻¹) ⬝ᵥ u) :
    NextGenerationMatrix.R0 (Matrix.vecMulVec u v) V = (v ᵥ* V⁻¹) ⬝ᵥ u := by
  classical
  let w := v ᵥ* V⁻¹
  let L : Matrix ι Unit ℂ := fun i _ => (u i : ℂ)
  let M : Matrix Unit ι ℂ := fun _ i => (w i : ℂ)
  have hLM : L * M = (Matrix.vecMulVec u w).map (algebraMap ℝ ℂ) := by
    ext i j
    rw [Matrix.mul_apply]
    simp [L, M, Matrix.vecMulVec, Matrix.map_apply]
  have hML : M * L = ((w ⬝ᵥ u) • (1 : Matrix Unit Unit ℝ)).map (algebraMap ℝ ℂ) := by
    ext i j
    cases i
    cases j
    rw [Matrix.mul_apply]
    simp [L, M, dotProduct, Matrix.map_apply]
  unfold NextGenerationMatrix.R0
  rw [Matrix.vecMulVec_mul, ← hLM, Matrix.spectralRadius_mul_comm, hML]
  simpa [NextGenerationMatrix.R0] using
    (NextGenerationMatrix.R0_smul_one_of_nonneg (ι := Unit) h (γ := 1) one_pos)

/-- **The basic reproduction number of the fractional quarantine model.** For admissible
parameters, the spectral radius of the next-generation matrix `F V⁻¹`
(`NextGenerationMatrix.R0`), with `F` the Jacobian of the new infections `ℱ`
(`hasFDerivAt_newInfections`) and `V` that of the other transfers `𝒱`
(`hasFDerivAt_transfers`) in `(I, A, E_q, H)` at `E₀`, is
`R₀ = ψ (ρ^α / η + θ^α (1 - ρ^α) / ξ)` with `ψ = β^α c^α (1 - q) Λ / μ^α`.

Source: Babaei et al., Chaos, Solitons and Fractals 142 (2021) 110418, Section 2.1, (5). -/
theorem nextGenerationMatrix_R0 (hp : p.IsAdmissible) :
    NextGenerationMatrix.R0 (newInfectionMatrix p) (transferMatrix p) = p.R0 := by
  have hη := hp.η_pos
  have hξ := hp.ξ_pos
  have hμ := hp.μ_rpow_pos
  have key : (![1, p.θ ^ p.α, 0, 0] ᵥ* (transferMatrix p)⁻¹) ⬝ᵥ
      ![p.β ^ p.α * p.c ^ p.α * p.ρ ^ p.α * (1 - p.q) * (p.Λ / p.μ ^ p.α),
        p.β ^ p.α * p.c ^ p.α * (1 - p.ρ ^ p.α) * (1 - p.q) * (p.Λ / p.μ ^ p.α),
        p.β ^ p.α * p.c ^ p.α * p.q * (p.Λ / p.μ ^ p.α), 0] = p.R0 := by
    rw [transferMatrix_inv hp]
    simp [transferInv, Matrix.vecMul, dotProduct, Fin.sum_univ_four, Parameters.R0,
      Parameters.ψ]
    field_simp
  have hR : 0 ≤ p.R0 := by
    have := Real.rpow_pos_of_pos hp.β_pos p.α
    have := Real.rpow_pos_of_pos hp.c_pos p.α
    have := Real.rpow_pos_of_pos hp.θ_pos p.α
    have := hp.Λ_pos
    have := hp.ρ_rpow_pos
    have h1 : 0 ≤ 1 - p.q := sub_nonneg.2 hp.q_le_one
    have h2 : 0 ≤ 1 - p.ρ ^ p.α := sub_nonneg.2 hp.ρ_rpow_le_one
    unfold Parameters.R0 Parameters.ψ
    positivity
  rw [newInfectionMatrix_eq_vecMulVec, R0_vecMulVec _ _ _ (key ▸ hR), key]

/-! #### Dependence on the traced fraction -/

/-- **Quarantine enters `R₀` only through `1 - q`**: `R₀ = (1 - q) R₀|_{q = 0}`, where
`R₀|_{q = 0}` is the reproduction number of the same parameters with `q = 0`.

Source: Babaei et al., Chaos, Solitons and Fractals 142 (2021) 110418, (5). -/
theorem R0_eq_one_sub_q_mul (p : Parameters) :
    p.R0 = (1 - p.q) * ({ p with q := 0 } : Parameters).R0 := by
  simp only [Parameters.R0, Parameters.ψ, Parameters.η, Parameters.ξ]
  ring

-- Without quarantine, `R₀` is positive.
theorem R0_q_zero_pos (hp : p.IsAdmissible) : 0 < ({ p with q := 0 } : Parameters).R0 := by
  have h : ({ p with q := 0 } : Parameters).R0 = p.β ^ p.α * p.c ^ p.α * p.Λ / p.μ ^ p.α *
      (p.ρ ^ p.α / p.η + p.θ ^ p.α * (1 - p.ρ ^ p.α) / p.ξ) := by
    simp only [Parameters.R0, Parameters.ψ, Parameters.η, Parameters.ξ]
    ring
  have := Real.rpow_pos_of_pos hp.β_pos p.α
  have := Real.rpow_pos_of_pos hp.c_pos p.α
  have := Real.rpow_pos_of_pos hp.θ_pos p.α
  have := hp.Λ_pos
  have := hp.ρ_rpow_pos
  have := hp.μ_rpow_pos
  have := hp.η_pos
  have := hp.ξ_pos
  have h2 : 0 ≤ 1 - p.ρ ^ p.α := sub_nonneg.2 hp.ρ_rpow_le_one
  rw [h]
  positivity

/-- **`R₀` is strictly decreasing in the traced fraction.** For admissible parameters, the
reproduction number `q ↦ R₀` of the parameters with traced fraction `q` is strictly decreasing;
it is linear in `q` by `R0_eq_one_sub_q_mul`.

Source: Babaei et al., Chaos, Solitons and Fractals 142 (2021) 110418, (5). -/
theorem strictAnti_R0 (hp : p.IsAdmissible) :
    StrictAnti fun q : ℝ => ({ p with q := q } : Parameters).R0 := by
  intro q₁ q₂ h
  have h0 := R0_q_zero_pos hp
  simp only
  rw [R0_eq_one_sub_q_mul { p with q := q₁ }, R0_eq_one_sub_q_mul { p with q := q₂ }]
  exact mul_lt_mul_of_pos_right (by linarith) h0

/-- **Quarantine threshold.** For admissible parameters, `R₀ < 1` iff the traced fraction
exceeds `1 - 1 / R₀|_{q = 0}`, where `R₀|_{q = 0}` is the reproduction number without
quarantine.

Source: Babaei et al., Chaos, Solitons and Fractals 142 (2021) 110418, (5). -/
theorem R0_lt_one_iff (hp : p.IsAdmissible) :
    p.R0 < 1 ↔ 1 - 1 / ({ p with q := 0 } : Parameters).R0 < p.q := by
  have h0 := R0_q_zero_pos hp
  rw [R0_eq_one_sub_q_mul, ← lt_div_iff₀ h0]
  constructor <;> intro h <;> linarith

/-! #### The endemic equilibrium without quarantine -/

-- Without quarantine, `R₀ = β^α c^α Λ / μ^α · (ρ^α / η + θ^α (1 - ρ^α) / ξ)`.
private theorem R0_of_q_eq_zero (hq : p.q = 0) :
    p.R0 = p.β ^ p.α * p.c ^ p.α * p.Λ / p.μ ^ p.α *
      (p.ρ ^ p.α / p.η + p.θ ^ p.α * (1 - p.ρ ^ p.α) / p.ξ) := by
  simp only [Parameters.R0, Parameters.ψ, hq, sub_zero, mul_one]

-- The equilibrium equations of the sub-model without quarantine determine every component.
private theorem IsEndemicEquilibrium.eq_all (hp : p.IsAdmissible) (hq : p.q = 0)
    {x : Fin 7 → ℝ} (hx : IsEndemicEquilibrium p x) :
    1 < p.R0 ∧ x 0 = p.Λ / (p.μ ^ p.α * p.R0) ∧
      x 1 = p.Λ * p.ρ ^ p.α / p.η * (1 - 1 / p.R0) ∧
      x 2 = p.Λ * (1 - p.ρ ^ p.α) / p.ξ * (1 - 1 / p.R0) ∧
      x 5 = p.δI ^ p.α * x 1 / (p.αA ^ p.α + p.γH ^ p.α) ∧
      x 6 = (p.γI ^ p.α * x 1 + p.γA ^ p.α * x 2 + p.γH ^ p.α * x 5) / p.αR ^ p.α := by
  obtain ⟨h, h3, h4, hS, hI, hA, -, -⟩ := hx
  have hη := hp.η_pos
  have hξ := hp.ξ_pos
  have hμ := hp.μ_rpow_pos
  have hρ := hp.ρ_rpow_pos
  have hβ := Real.rpow_pos_of_pos hp.β_pos p.α
  have hc := Real.rpow_pos_of_pos hp.c_pos p.α
  have hθ := Real.rpow_pos_of_pos hp.θ_pos p.α
  have hΛ := hp.Λ_pos
  have h1ρ : 0 ≤ 1 - p.ρ ^ p.α := sub_nonneg.2 hp.ρ_rpow_le_one
  have hb : 0 < p.αA ^ p.α + p.γH ^ p.α :=
    add_pos (Real.rpow_pos_of_pos hp.αA_pos _) (Real.rpow_pos_of_pos hp.γH_pos _)
  have hαR := Real.rpow_pos_of_pos hp.αR_pos p.α
  have hR0 := R0_of_q_eq_zero hq
  have e0 := congrFun h 0
  have e1 := congrFun h 1
  have e2 := congrFun h 2
  have e5 := congrFun h 5
  have e6 := congrFun h 6
  simp only [field, hq, h3, h4, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one,
    Pi.zero_apply, sub_zero, mul_zero, add_zero, mul_one] at e0 e1 e2 e5 e6
  set B := p.β ^ p.α
  set C := p.c ^ p.α
  set ρα := p.ρ ^ p.α
  set θα := p.θ ^ p.α
  set M := p.μ ^ p.α
  set S := x 0
  set I := x 1
  set A := x 2
  obtain ⟨K, hKdef⟩ : ∃ K, K = ρα / p.η + θα * (1 - ρα) / p.ξ := ⟨_, rfl⟩
  have hK0 : 0 < K := by rw [hKdef]; positivity
  have hR0' : p.R0 = B * C * p.Λ / M * K := by rw [hR0, hKdef]
  -- the force of infection `Φ = β^α c^α S (I + θ^α A)`
  set Φ := B * C * S * (I + θα * A) with hΦ
  have hI' : p.η * I = ρα * Φ := by linear_combination -e1 - ρα * hΦ
  have hA' : p.ξ * A = (1 - ρα) * Φ := by linear_combination -e2 - (1 - ρα) * hΦ
  have hΦpos : 0 < Φ := by
    have : 0 < ρα * Φ := hI' ▸ mul_pos hη hI
    exact pos_of_mul_pos_right this hρ.le
  -- `β^α c^α S K = 1`
  have hBCSK : B * C * S * K = 1 := by
    have h' : Φ * (p.η * p.ξ) = Φ * (B * C * S * (p.ξ * ρα + p.η * θα * (1 - ρα))) := by
      linear_combination (p.η * p.ξ) * hΦ + (B * C * S * p.ξ) * hI' +
        (B * C * S * p.η * θα) * hA'
    have h'' := mul_left_cancel₀ hΦpos.ne' h'
    have hη0 := hη.ne'
    have hξ0 := hξ.ne'
    have hsplit : B * C * S * K =
        B * C * S * (p.ξ * ρα + p.η * θα * (1 - ρα)) / (p.η * p.ξ) := by
      rw [hKdef]
      field_simp
    rw [hsplit, ← h'', div_self (mul_pos hη hξ).ne']
  have hRpos : 0 < p.R0 := by rw [hR0']; positivity
  have hSR : S = p.Λ / (M * p.R0) := by
    rw [eq_div_iff (mul_pos hμ hRpos).ne', hR0']
    have hM0 := hμ.ne'
    field_simp
    linear_combination hBCSK
  have hΦL : Φ = p.Λ * (1 - 1 / p.R0) := by
    have hMS : M * S = p.Λ / p.R0 := by
      rw [hSR]
      field_simp
    have : p.Λ - Φ - M * S = 0 := by linear_combination e0 - hΦ
    rw [mul_sub, mul_one, mul_one_div]
    linarith
  refine ⟨?_, hSR, ?_, ?_, ?_, ?_⟩
  · have h' : 0 < p.Λ * (1 - 1 / p.R0) := hΦL ▸ hΦpos
    have : 0 < 1 - 1 / p.R0 := pos_of_mul_pos_right h' hΛ.le
    rwa [sub_pos, div_lt_one hRpos] at this
  · rw [div_mul_eq_mul_div, eq_div_iff hη.ne']
    linear_combination hI' + ρα * hΦL
  · rw [div_mul_eq_mul_div, eq_div_iff hξ.ne']
    linear_combination hA' + (1 - ρα) * hΦL
  · rw [eq_div_iff hb.ne']
    linear_combination -e5
  · rw [eq_div_iff hαR.ne']
    linear_combination -e6

/-- **The endemic equilibrium without quarantine.** For admissible parameters with `q = 0` and
`ρ < 1`, a positive endemic equilibrium of the sub-model without quarantine
(`IsEndemicEquilibrium`) exists iff `R₀ > 1`; it is unique; and it has
`S* = Λ / (μ^α R₀)`, `I* = Λ ρ^α / η (1 - 1 / R₀)` and `A* = Λ (1 - ρ^α) / ξ (1 - 1 / R₀)`.

Source: Babaei et al., Chaos, Solitons and Fractals 142 (2021) 110418, Section 3, Theorem 3, (22)
and the formulas for `S*` and `A*` that follow it in its proof, with `0 < ρ < 1`: for `ρ = 1`
the formulas give `A* = 0`, and for `ρ = 0` they give `I* = 0`. -/
theorem endemic_equilibrium (hp : p.IsAdmissible) (hq : p.q = 0) (hρ : p.ρ < 1) :
    ((∃ x, IsEndemicEquilibrium p x) ↔ 1 < p.R0) ∧
      (∀ x y, IsEndemicEquilibrium p x → IsEndemicEquilibrium p y → x = y) ∧
      ∀ x, IsEndemicEquilibrium p x →
        x 0 = p.Λ / (p.μ ^ p.α * p.R0) ∧ x 1 = p.Λ * p.ρ ^ p.α / p.η * (1 - 1 / p.R0) ∧
          x 2 = p.Λ * (1 - p.ρ ^ p.α) / p.ξ * (1 - 1 / p.R0) := by
  refine ⟨⟨fun ⟨x, hx⟩ => (IsEndemicEquilibrium.eq_all hp hq hx).1, fun hR => ?_⟩,
    fun x y hx hy => ?_, fun x hx => ?_⟩
  · -- the equilibrium for `R₀ > 1`
    have hη := hp.η_pos
    have hξ := hp.ξ_pos
    have hμ := hp.μ_rpow_pos
    have hρα := hp.ρ_rpow_pos
    have hβ := Real.rpow_pos_of_pos hp.β_pos p.α
    have hc := Real.rpow_pos_of_pos hp.c_pos p.α
    have hθ := Real.rpow_pos_of_pos hp.θ_pos p.α
    have hΛ := hp.Λ_pos
    have h1ρ : 0 < 1 - p.ρ ^ p.α :=
      sub_pos.2 (Real.rpow_lt_one hp.ρ_pos.le hρ hp.α_pos)
    have hb : 0 < p.αA ^ p.α + p.γH ^ p.α :=
      add_pos (Real.rpow_pos_of_pos hp.αA_pos _) (Real.rpow_pos_of_pos hp.γH_pos _)
    have hαR := Real.rpow_pos_of_pos hp.αR_pos p.α
    have hγI := Real.rpow_pos_of_pos hp.γI_pos p.α
    have hγA := Real.rpow_pos_of_pos hp.γA_pos p.α
    have hγH := Real.rpow_pos_of_pos hp.γH_pos p.α
    have hδI := Real.rpow_pos_of_pos hp.δI_pos p.α
    have hR0 := R0_of_q_eq_zero hq
    have hRpos : 0 < p.R0 := by linarith
    have hfrac : 0 < 1 - 1 / p.R0 := by
      rw [sub_pos, div_lt_one hRpos]
      exact hR
    obtain ⟨K, hKdef⟩ : ∃ K, K = p.ρ ^ p.α / p.η + p.θ ^ p.α * (1 - p.ρ ^ p.α) / p.ξ :=
      ⟨_, rfl⟩
    have hK0 : 0 < K := by rw [hKdef]; positivity
    have hR0' : p.R0 = p.β ^ p.α * p.c ^ p.α * p.Λ / p.μ ^ p.α * K := by rw [hR0, hKdef]
    obtain ⟨S, hSdef⟩ : ∃ S, S = p.Λ / (p.μ ^ p.α * p.R0) := ⟨_, rfl⟩
    obtain ⟨I, hIdef⟩ : ∃ I, I = p.Λ * p.ρ ^ p.α / p.η * (1 - 1 / p.R0) := ⟨_, rfl⟩
    obtain ⟨A, hAdef⟩ : ∃ A, A = p.Λ * (1 - p.ρ ^ p.α) / p.ξ * (1 - 1 / p.R0) := ⟨_, rfl⟩
    obtain ⟨H, hHdef⟩ : ∃ H, H = p.δI ^ p.α * I / (p.αA ^ p.α + p.γH ^ p.α) := ⟨_, rfl⟩
    obtain ⟨R, hRdef⟩ : ∃ R,
        R = (p.γI ^ p.α * I + p.γA ^ p.α * A + p.γH ^ p.α * H) / p.αR ^ p.α := ⟨_, rfl⟩
    have hS : 0 < S := by rw [hSdef]; positivity
    have hI : 0 < I := by rw [hIdef]; positivity
    have hA : 0 < A := by rw [hAdef]; positivity
    have hH : 0 < H := by rw [hHdef]; positivity
    have hRc : 0 < R := by rw [hRdef]; positivity
    have hsum : I + p.θ ^ p.α * A = p.Λ * (1 - 1 / p.R0) * K := by
      rw [hIdef, hAdef, hKdef]
      ring
    have hkey : p.β ^ p.α * p.c ^ p.α * S * K = 1 := by
      rw [hSdef, hR0']
      field_simp
    have hMS : p.μ ^ p.α * S = p.Λ / p.R0 := by
      rw [hSdef]
      field_simp
    have hηI : p.η * I = p.Λ * p.ρ ^ p.α * (1 - 1 / p.R0) := by
      rw [hIdef]
      field_simp
    have hξA : p.ξ * A = p.Λ * (1 - p.ρ ^ p.α) * (1 - 1 / p.R0) := by
      rw [hAdef]
      field_simp
    have hbH : (p.αA ^ p.α + p.γH ^ p.α) * H = p.δI ^ p.α * I := by
      rw [hHdef]
      field_simp
    have hαRR : p.αR ^ p.α * R = p.γI ^ p.α * I + p.γA ^ p.α * A + p.γH ^ p.α * H := by
      rw [hRdef]
      field_simp
    refine ⟨![S, I, A, 0, 0, H, R], ?_, rfl, rfl, hS, hI, hA, hH, hRc⟩
    funext i
    fin_cases i <;>
      simp only [field, hq, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one,
        Pi.zero_apply, sub_zero, mul_zero, add_zero, mul_one, Fin.zero_eta, Fin.mk_one,
        Fin.reduceFinMk, Fin.isValue]
    · linear_combination (-(p.c ^ p.α * p.β ^ p.α * S)) * hsum -
        (p.Λ * (1 - 1 / p.R0)) * hkey - hMS
    · linear_combination (p.β ^ p.α * p.c ^ p.α * p.ρ ^ p.α * S) * hsum +
        (p.Λ * p.ρ ^ p.α * (1 - 1 / p.R0)) * hkey - hηI
    · linear_combination (p.β ^ p.α * p.c ^ p.α * (1 - p.ρ ^ p.α) * S) * hsum +
        (p.Λ * (1 - p.ρ ^ p.α) * (1 - 1 / p.R0)) * hkey - hξA
    · ring
    · ring
    · linear_combination -hbH
    · linear_combination -hαRR
  · obtain ⟨-, x0, x1, x2, x5, x6⟩ := IsEndemicEquilibrium.eq_all hp hq hx
    obtain ⟨-, y0, y1, y2, y5, y6⟩ := IsEndemicEquilibrium.eq_all hp hq hy
    have e5 : x 5 = y 5 := by rw [x5, y5, x1, y1]
    have e6 : x 6 = y 6 := by rw [x6, y6, e5, x1, y1, x2, y2]
    funext i
    fin_cases i
    · exact x0.trans y0.symm
    · exact x1.trans y1.symm
    · exact x2.trans y2.symm
    · exact hx.2.1.trans hy.2.1.symm
    · exact hx.2.2.1.trans hy.2.2.1.symm
    · exact e5
    · exact e6
  · obtain ⟨-, x0, x1, x2, -, -⟩ := IsEndemicEquilibrium.eq_all hp hq hx
    exact ⟨x0, x1, x2⟩

end Proofs

end Domains.Biology.Epidemiology.FractionalQuarantineAsymptomatic
