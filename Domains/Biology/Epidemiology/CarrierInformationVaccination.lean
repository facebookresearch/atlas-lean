/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Domains.Biology.Dynamics.PlanarStability
import MathlibExt.Analysis.ODE.InvariantRegions
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Carrier epidemic model with information-dependent vaccination

For a disease with asymptomatic carriers, such as meningococcal meningitis, the population is
split into susceptible `S`, vaccinated `V`, carriers `C`, infectious `I` and recovered `R`
individuals, with total `N = S + V + C + I + R`, and `M` is an information index built from past
prevalence. Susceptible individuals are recruited at rate `Λ` and vaccinated, for life, at the
rate `ν₀ + b M`, which grows with the information index. Contacts with carriers and infectious
individuals make susceptible individuals carriers, at the force of infection
`λ = β (ε C + I) / N`, where `ε` weights the infectiousness of carriers. Carriers become infectious
at rate `σ` and recover at rate `δ`; infectious individuals recover at rate `ρ` and die of the
disease at rate `d`; recovered individuals lose immunity at rate `φ`; and everyone dies at the
natural rate `μ`. The model of Buonomo, d'Onofrio, Kassa and Workineh is

  `S' = Λ - λ S - (ν₀ + b M) S + φ R - μ S`,   `V' = (ν₀ + b M) S - μ V`,
  `C' = λ S - (σ + δ + μ) C`,   `I' = σ C - (ρ + μ + d) I`,
  `R' = δ C + ρ I - (φ + μ) R`,   `M' = a (k I - M)`

(`field`). The last equation is the linear chain trick: for `a > 0` and a continuous bounded
prevalence history `I`, the information index `M(t) = ∫_{-∞}^t k I(τ) a e^{-a (t - τ)} dτ`
(`informationIndex`), whose memory kernel `s ↦ a e^{-a s}` has total weight `1` and mean `1 / a`
on `(0, ∞)` (`integral_memoryKernel`, `integral_mul_memoryKernel`), satisfies `M' = a (k I - M)`
(`hasDerivAt_informationIndex`).

The total population changes at rate `N' = Λ - μ N - d I` (`totalPopulation_field`). For
admissible parameters (`Parameters.IsAdmissible`: every parameter positive and `ε ≥ 1`), a
solution on `[0, T]`, with two-sided derivatives at every `t ∈ [0, T]`, that starts with
nonnegative compartments and index and `N > 0` keeps them nonnegative and `N` positive
(`nonneg_of_hasDerivAt`). The region `Ω` (`feasibleRegion`), where moreover `M ≤ k Ñ` and
`Ñ μ / (μ + d) ≤ N ≤ Ñ` with `Ñ = Λ / μ`, is positively invariant (`mapsTo_feasibleRegion`), and
it attracts every such solution defined on `[0, ∞)`: for every `η > 0`, eventually
`M ≤ k Ñ + η` and `Ñ μ / (μ + d) - η ≤ N ≤ Ñ + η` (`eventually_near_feasibleRegion`).

The equilibria with `C = I = 0` are exactly the disease-free equilibrium
`E₀ = (Λ / (μ + ν₀), ν₀ Λ / (μ (μ + ν₀)), 0, 0, 0, 0)` (`eq_dfe_iff`, for `μ`, `μ + ν₀`, `φ + μ`
and `a` nonzero). With `(C, I)` as infected compartments, the infected rates split as `ℱ - 𝒱` into
new infections `ℱ = (λ S, 0)` and other transfers `𝒱 = ((σ + δ + μ) C, -σ C + (ρ + μ + d) I)`
(`field_infected`). For `μ` and `μ + ν₀` nonzero, the total population at `E₀` is
`N₀ = Λ / μ` (`totalPopulation_dfe`). For `Λ`, `μ` and `μ + ν₀` nonzero, the susceptible fraction
there is `S₀ / N₀ = μ / (μ + ν₀)` (`dfe_div_totalPopulation`), and the Jacobians of `ℱ` and `𝒱` in
`(C, I)` at `E₀` are

  `F = (β μ / (μ + ν₀)) [[ε, 1], [0, 0]]`,   `V = [[σ + δ + μ, 0], [-σ, ρ + μ + d]]`

(`hasFDerivAt_newInfections`, `hasFDerivAt_transfers`). For `σ + δ + μ` and `ρ + μ + d` nonzero,
the next-generation matrix is

  `F V⁻¹ = [[R₀, β μ / ((μ + ν₀) (ρ + μ + d))], [0, 0]]`,
  `R₀ = β μ / ((μ + ν₀) (σ + δ + μ)) * (ε + σ / (ρ + μ + d))`

(`newInfectionMatrix_mul_inv`), and for `β, ε, μ, σ ≥ 0`, `μ + ν₀ > 0`, `σ + δ + μ > 0` and
`ρ + μ + d > 0` the basic reproduction number of
`MathlibExt.Biology.Epidemiology.NextGenerationMatrix`, the spectral radius of `F V⁻¹`, is `R₀`
(`R0_eq`); then `F - V` is Hurwitz iff `R₀ < 1` (`isHurwitz_iff`) and has an eigenvalue with
positive real part iff `R₀ > 1` (`exists_re_pos_iff`). The behavioural parameters `b`, `k` and
`a` enter neither `E₀` nor `R₀`: the information index vanishes at `E₀`.

## Main definitions

* `Parameters`, `Parameters.IsAdmissible`: the parameters and their standing hypotheses.
* `field`: the vector field of the model.
* `informationIndex`: the information index with exponentially fading memory.
* `feasibleRegion`: the region `Ω`.
* `dfe`: the disease-free equilibrium `E₀`.
* `R0`: the basic reproduction number.

## Main results

* `reproduction_number`: for admissible parameters, the weight and mean of the memory kernel,
  the linear chain trick, the positive invariance and the attraction of `Ω`, the disease-free
  equilibrium, the next-generation split with its Jacobians `F` and `V`, and `R₀ = ρ(F V⁻¹)`.

## References

* B. Buonomo, A. d'Onofrio, S. M. Kassa and Y. H. Workineh, *Modeling the effects of
  information-dependent vaccination behavior on meningitis transmission*, Math. Methods Appl. Sci.
  45 (2022) 732–748, <https://doi.org/10.1002/mma.7808> (preprint arXiv:2005.11823), Sections 2
  and 3.
* P. van den Driessche and J. Watmough, *Reproduction numbers and sub-threshold endemic
  equilibria for compartmental models of disease transmission*, Math. Biosci. 180 (2002) 29–48.
-/

@[expose] public section

open Matrix Set Filter Topology

namespace Domains.Biology.Epidemiology.CarrierInformationVaccination

open MathlibExt.Biology.Epidemiology

/-! ### The model -/

/-- **Parameters of the carrier model with information-dependent vaccination**, with no sign
assumptions: recruitment rate `Λ`, transmission rate `β`, relative infectiousness `ε` of carriers,
natural death rate `μ`, baseline vaccination rate `ν₀`, slope `b` of the vaccination rate in the
information index, rate `σ` at which carriers become infectious, recovery rates `δ` of carriers
and `ρ` of infectious individuals, disease-induced death rate `d`, rate `φ` of loss of immunity,
inverse `a` of the mean memory of the information index, and information `k` per infectious
individual.

Source: B. Buonomo, A. d'Onofrio, S. M. Kassa and Y. H. Workineh, Math. Methods Appl. Sci. 45
(2022) 732–748, model (10) and Table 1. -/
structure Parameters where
  /-- Recruitment rate of susceptible individuals. -/
  Λ : ℝ
  /-- Transmission rate. -/
  β : ℝ
  /-- Infectiousness of carriers relative to infectious individuals. -/
  ε : ℝ
  /-- Natural death rate. -/
  μ : ℝ
  /-- Baseline vaccination rate, independent of information. -/
  ν₀ : ℝ
  /-- Slope of the vaccination rate in the information index. -/
  b : ℝ
  /-- Rate at which carriers become infectious. -/
  σ : ℝ
  /-- Recovery rate of carriers. -/
  δ : ℝ
  /-- Recovery rate of infectious individuals. -/
  ρ : ℝ
  /-- Disease-induced death rate. -/
  d : ℝ
  /-- Rate at which recovered individuals lose immunity. -/
  φ : ℝ
  /-- Inverse of the mean memory of the information index. -/
  a : ℝ
  /-- Information per infectious individual. -/
  k : ℝ

/-- **Standing hypotheses of the carrier model**: every parameter is positive, and carriers are
at least as infectious as infectious individuals, `ε ≥ 1`.

Source: Buonomo, d'Onofrio, Kassa and Workineh, Math. Methods Appl. Sci. 45 (2022) 732–748,
Section 2. -/
structure Parameters.IsAdmissible (p : Parameters) : Prop where
  Λ_pos : 0 < p.Λ
  β_pos : 0 < p.β
  one_le_ε : 1 ≤ p.ε
  μ_pos : 0 < p.μ
  ν₀_pos : 0 < p.ν₀
  b_pos : 0 < p.b
  σ_pos : 0 < p.σ
  δ_pos : 0 < p.δ
  ρ_pos : 0 < p.ρ
  d_pos : 0 < p.d
  φ_pos : 0 < p.φ
  a_pos : 0 < p.a
  k_pos : 0 < p.k

-- The total population `N = S + V + C + I + R` of a state `x = (S, V, C, I, R, M)`.
def totalPopulation (x : Fin 6 → ℝ) : ℝ :=
  x 0 + x 1 + x 2 + x 3 + x 4

-- The force of infection `λ = β (ε C + I) / N` of a state `x = (S, V, C, I, R, M)`.
noncomputable def forceOfInfection (p : Parameters) (x : Fin 6 → ℝ) : ℝ :=
  p.β * (p.ε * x 2 + x 3) / totalPopulation x

/-- **Vector field of the carrier model with information-dependent vaccination.** For the state
`x = (S, V, C, I, R, M)` (`x 0 = S` susceptible, `x 1 = V` vaccinated, `x 2 = C` carriers,
`x 3 = I` infectious, `x 4 = R` recovered, `x 5 = M` information index), with total population
`N = S + V + C + I + R` and force of infection `λ = β (ε C + I) / N`, the right-hand side of

  `S' = Λ - λ S - (ν₀ + b M) S + φ R - μ S`,   `V' = (ν₀ + b M) S - μ V`,
  `C' = λ S - (σ + δ + μ) C`,   `I' = σ C - (ρ + μ + d) I`,
  `R' = δ C + ρ I - (φ + μ) R`,   `M' = a (k I - M)`.

Lean's convention `a / 0 = 0` applies when `N = 0`.

Source: Buonomo, d'Onofrio, Kassa and Workineh, Math. Methods Appl. Sci. 45 (2022) 732–748,
model (10) with the force of infection (2). -/
noncomputable def field (p : Parameters) (x : Fin 6 → ℝ) : Fin 6 → ℝ :=
  ![p.Λ - forceOfInfection p x * x 0 - (p.ν₀ + p.b * x 5) * x 0 + p.φ * x 4 - p.μ * x 0,
    (p.ν₀ + p.b * x 5) * x 0 - p.μ * x 1,
    forceOfInfection p x * x 0 - (p.σ + p.δ + p.μ) * x 2,
    p.σ * x 2 - (p.ρ + p.μ + p.d) * x 3,
    p.δ * x 2 + p.ρ * x 3 - (p.φ + p.μ) * x 4,
    p.a * (p.k * x 3 - x 5)]

/-- **Information index with exponentially fading memory.** For a prevalence history
`I : ℝ → ℝ`, a memory rate `a` and an information `k` per infectious individual, the information
index at time `t` is

  `M(t) = ∫_{-∞}^t k I(τ) a e^{-a (t - τ)} dτ`,

past prevalence weighted by the exponential memory kernel `s ↦ a e^{-a s}`. The integral is
Lebesgue's (`0` when the integrand is not integrable).

Source: Buonomo, d'Onofrio, Kassa and Workineh, Math. Methods Appl. Sci. 45 (2022) 732–748,
the index (4) with the information (8) and the kernel (9). -/
noncomputable def informationIndex (a k : ℝ) (I : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ τ in Iic t, k * I τ * (a * Real.exp (-(a * (t - τ))))

/-- **Feasible region of the carrier model with information-dependent vaccination.** The region
`Ω` of the states `x = (S, V, C, I, R, M)` with every compartment and the information index
nonnegative, `M ≤ k Ñ` and `Ñ μ / (μ + d) ≤ S + V + C + I + R ≤ Ñ`, where `Ñ = Λ / μ`.

Source: Buonomo, d'Onofrio, Kassa and Workineh, Math. Methods Appl. Sci. 45 (2022) 732–748,
the set (11) of Proposition 1. -/
def feasibleRegion (p : Parameters) : Set (Fin 6 → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ x 5 ≤ p.k * (p.Λ / p.μ) ∧
    p.Λ / p.μ * (p.μ / (p.μ + p.d)) ≤ totalPopulation x ∧ totalPopulation x ≤ p.Λ / p.μ}

/-- **Disease-free equilibrium of the carrier model with information-dependent vaccination.** The
state `E₀ = (S₀, V₀, 0, 0, 0, 0)` with `S₀ = Λ / (μ + ν₀)` and `V₀ = ν₀ Λ / (μ (μ + ν₀))`. Lean's
convention `a / 0 = 0` applies.

Source: Buonomo, d'Onofrio, Kassa and Workineh, Math. Methods Appl. Sci. 45 (2022) 732–748,
(13). -/
noncomputable def dfe (p : Parameters) : Fin 6 → ℝ :=
  ![p.Λ / (p.μ + p.ν₀), p.ν₀ * p.Λ / (p.μ * (p.μ + p.ν₀)), 0, 0, 0, 0]

/-- **Basic reproduction number of the carrier model**,

  `R₀ = β μ / ((μ + ν₀) (σ + δ + μ)) * (ε + σ / (ρ + μ + d))`.

Lean's convention `a / 0 = 0` applies.

Source: Buonomo, d'Onofrio, Kassa and Workineh, Math. Methods Appl. Sci. 45 (2022) 732–748,
(14). -/
noncomputable def R0 (p : Parameters) : ℝ :=
  p.β * p.μ / ((p.μ + p.ν₀) * (p.σ + p.δ + p.μ)) * (p.ε + p.σ / (p.ρ + p.μ + p.d))

/-! ### The next-generation split -/

-- The rates `ℱ = (λ S, 0)` at which new infections appear in the infected compartments
-- `(C, I)`: infection makes carriers, and no one is infected straight into `I`.
noncomputable def newInfections (p : Parameters) (x : Fin 6 → ℝ) : Fin 2 → ℝ :=
  ![forceOfInfection p x * x 0, 0]

-- The other transfers `𝒱 = ((σ + δ + μ) C, -σ C + (ρ + μ + d) I)` out of (and, for `I`, into)
-- the infected compartments `(C, I)`.
def transfers (p : Parameters) (x : Fin 6 → ℝ) : Fin 2 → ℝ :=
  ![(p.σ + p.δ + p.μ) * x 2, -(p.σ * x 2) + (p.ρ + p.μ + p.d) * x 3]

-- The new-infection matrix `F = (β μ / (μ + ν₀)) [[ε, 1], [0, 0]]`: for `Λ ≠ 0`, `μ ≠ 0` and
-- `μ + ν₀ ≠ 0`, the Jacobian of `ℱ` in `(C, I)` at the disease-free equilibrium
-- (`hasFDerivAt_newInfections`).
noncomputable def newInfectionMatrix (p : Parameters) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![p.β * p.μ / (p.μ + p.ν₀) * p.ε, p.β * p.μ / (p.μ + p.ν₀); 0, 0]

-- The transition matrix `V = [[σ + δ + μ, 0], [-σ, ρ + μ + d]]`: the Jacobian of `𝒱` in
-- `(C, I)`, which is linear (`hasFDerivAt_transfers`).
def transferMatrix (p : Parameters) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![p.σ + p.δ + p.μ, 0; -p.σ, p.ρ + p.μ + p.d]

/-! ### Proofs -/

section Proofs

variable {p : Parameters}

-- The total population changes at rate `N' = Λ - μ N - d I`.
theorem totalPopulation_field (p : Parameters) (x : Fin 6 → ℝ) :
    totalPopulation (field p x) = p.Λ - p.μ * totalPopulation x - p.d * x 3 := by
  simp only [totalPopulation, field]
  simp
  ring

-- The infected components of the vector field are `C' = ℱ₁ - 𝒱₁` and `I' = ℱ₂ - 𝒱₂`.
theorem field_infected (p : Parameters) (x : Fin 6 → ℝ) :
    field p x 2 = newInfections p x 0 - transfers p x 0 ∧
      field p x 3 = newInfections p x 1 - transfers p x 1 := by
  simp only [field, newInfections, transfers]
  constructor
  · simp
  · simp
    ring

-- For `μ ≠ 0`, `μ + ν₀ ≠ 0`, `φ + μ ≠ 0` and `a ≠ 0`, the equilibria with no carriers and no
-- infectious individuals are exactly the disease-free equilibrium.
theorem eq_dfe_iff (hμ : p.μ ≠ 0) (hμν : p.μ + p.ν₀ ≠ 0) (hφμ : p.φ + p.μ ≠ 0) (ha : p.a ≠ 0)
    (x : Fin 6 → ℝ) : (field p x = 0 ∧ x 2 = 0 ∧ x 3 = 0) ↔ x = dfe p := by
  constructor
  · rintro ⟨hf, h2, h3⟩
    have hlam : forceOfInfection p x = 0 := by simp [forceOfInfection, h2, h3]
    have e0 : p.Λ - (p.ν₀ + p.b * x 5) * x 0 + p.φ * x 4 - p.μ * x 0 = 0 := by
      simpa [field, hlam] using congrFun hf 0
    have e1 : (p.ν₀ + p.b * x 5) * x 0 - p.μ * x 1 = 0 := by
      simpa [field] using congrFun hf 1
    have e4 : p.δ * x 2 + p.ρ * x 3 - (p.φ + p.μ) * x 4 = 0 := by
      simpa [field] using congrFun hf 4
    have e5 : p.a * (p.k * x 3 - x 5) = 0 := by
      simpa [field] using congrFun hf 5
    have h5 : x 5 = 0 := by
      have := (mul_eq_zero.1 e5).resolve_left ha
      rw [h3] at this
      linarith
    have h4 : x 4 = 0 := by
      have : (p.φ + p.μ) * x 4 = 0 := by
        rw [h2, h3] at e4
        linarith
      exact (mul_eq_zero.1 this).resolve_left hφμ
    have hS : x 0 = p.Λ / (p.μ + p.ν₀) := by
      rw [eq_div_iff hμν]
      rw [h4, h5] at e0
      linarith
    have hV : x 1 = p.ν₀ * p.Λ / (p.μ * (p.μ + p.ν₀)) := by
      rw [eq_div_iff (mul_ne_zero hμ hμν)]
      rw [h5, hS] at e1
      field_simp at e1
      linarith
    funext i
    fin_cases i
    · exact hS
    · exact hV
    · exact h2
    · exact h3
    · exact h4
    · exact h5
  · rintro rfl
    refine ⟨?_, rfl, rfl⟩
    have hlam : forceOfInfection p (dfe p) = 0 := by simp [forceOfInfection, dfe]
    funext i
    fin_cases i <;> simp only [field, hlam] <;> simp [dfe]
    · field_simp
      ring
    · field_simp
      ring

-- The total population at the disease-free equilibrium is `N₀ = S₀ + V₀ = Λ / μ`, for `μ ≠ 0`
-- and `μ + ν₀ ≠ 0`.
theorem totalPopulation_dfe (hμ : p.μ ≠ 0) (hμν : p.μ + p.ν₀ ≠ 0) :
    totalPopulation (dfe p) = p.Λ / p.μ := by
  simp only [totalPopulation, dfe]
  simp
  field_simp

-- At the disease-free equilibrium the susceptible fraction is `S₀ / N₀ = μ / (μ + ν₀)`, for
-- `Λ ≠ 0`, `μ ≠ 0` and `μ + ν₀ ≠ 0`.
theorem dfe_div_totalPopulation (hΛ : p.Λ ≠ 0) (hμ : p.μ ≠ 0) (hμν : p.μ + p.ν₀ ≠ 0) :
    dfe p 0 / totalPopulation (dfe p) = p.μ / (p.μ + p.ν₀) := by
  rw [totalPopulation_dfe hμ hμν]
  simp only [dfe]
  simp
  field_simp

-- `F` is the Jacobian of `ℱ` in the infected compartments `(C, I)` at the disease-free
-- equilibrium, for `Λ ≠ 0`, `μ ≠ 0` and `μ + ν₀ ≠ 0`.
theorem hasFDerivAt_newInfections (hΛ : p.Λ ≠ 0) (hμ : p.μ ≠ 0) (hμν : p.μ + p.ν₀ ≠ 0) :
    HasFDerivAt (fun z : Fin 2 → ℝ => newInfections p (dfe p + ![0, 0, z 0, z 1, 0, 0]))
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (newInfectionMatrix p))) 0 := by
  have hN := totalPopulation_dfe hμ hμν
  have hfrac := dfe_div_totalPopulation hΛ hμ hμν
  set N₀ := totalPopulation (dfe p)
  set S₀ := dfe p 0
  have hN₀ : N₀ ≠ 0 := by rw [hN]; exact div_ne_zero hΛ hμ
  have key : (fun z : Fin 2 → ℝ => newInfections p (dfe p + ![0, 0, z 0, z 1, 0, 0])) =
      fun z => ![p.β * (p.ε * z 0 + z 1) * (S₀ * (N₀ + z 0 + z 1)⁻¹), 0] := by
    funext z i
    fin_cases i
    · simp only [newInfections, forceOfInfection, totalPopulation, S₀, N₀]
      simp [dfe]
      ring
    · simp [newInfections]
  rw [key]
  -- the numerator and its derivative
  have hA : HasFDerivAt (fun z : Fin 2 → ℝ => p.β * (p.ε * z 0 + z 1))
      (p.β • (p.ε • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0 +
        ContinuousLinearMap.proj 1)) 0 :=
    (((hasFDerivAt_apply 0 (0 : Fin 2 → ℝ)).const_smul p.ε).add
      (hasFDerivAt_apply 1 (0 : Fin 2 → ℝ))).const_smul p.β
  have hD : DifferentiableAt ℝ (fun z : Fin 2 → ℝ => N₀ + z 0 + z 1) 0 := by fun_prop
  have hne : N₀ + (0 : Fin 2 → ℝ) 0 + (0 : Fin 2 → ℝ) 1 ≠ 0 := by
    rw [Pi.zero_apply, Pi.zero_apply, add_zero, add_zero]
    exact hN₀
  have hB : DifferentiableAt ℝ (fun z : Fin 2 → ℝ => S₀ * (N₀ + z 0 + z 1)⁻¹) 0 :=
    (differentiableAt_const S₀).mul (hD.fun_inv hne)
  refine hasFDerivAt_pi'.2 (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
  · refine (hA.mul hB.hasFDerivAt).congr_fderiv ?_
    have hq : S₀ * N₀⁻¹ = p.μ / (p.μ + p.ν₀) := by rw [← div_eq_mul_inv, hfrac]
    refine ContinuousLinearMap.ext fun z => ?_
    simp [newInfectionMatrix, dotProduct, Fin.sum_univ_two, hq]
    ring
  · refine (hasFDerivAt_const (0 : ℝ) (0 : Fin 2 → ℝ)).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun z => ?_
    simp [newInfectionMatrix, dotProduct, Fin.sum_univ_two]

-- `V` is the Jacobian of `𝒱` in `(C, I)` at the disease-free equilibrium (`𝒱` is linear).
theorem hasFDerivAt_transfers (p : Parameters) :
    HasFDerivAt (fun z : Fin 2 → ℝ => transfers p (dfe p + ![0, 0, z 0, z 1, 0, 0]))
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (transferMatrix p))) 0 := by
  have : (fun z : Fin 2 → ℝ => transfers p (dfe p + ![0, 0, z 0, z 1, 0, 0])) =
      ⇑(LinearMap.toContinuousLinearMap (Matrix.toLin' (transferMatrix p))) := by
    funext z i
    fin_cases i
    · simp [transfers, transferMatrix, dfe, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · simp [transfers, transferMatrix, dfe, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [this]
  exact ContinuousLinearMap.hasFDerivAt _

-- `F` is entrywise nonnegative for `β ≥ 0`, `ε ≥ 0`, `μ ≥ 0` and `μ + ν₀ > 0`.
theorem newInfectionMatrix_nonneg (hβ : 0 ≤ p.β) (hε : 0 ≤ p.ε) (hμ : 0 ≤ p.μ)
    (hμν : 0 < p.μ + p.ν₀) (i j : Fin 2) : 0 ≤ newInfectionMatrix p i j := by
  have hq : 0 ≤ p.β * p.μ / (p.μ + p.ν₀) := by positivity
  fin_cases i <;> fin_cases j
  · exact mul_nonneg hq hε
  · exact hq
  · exact le_refl (0 : ℝ)
  · exact le_refl (0 : ℝ)

-- `V` is a nonsingular M-matrix for `σ ≥ 0`, `σ + δ + μ > 0` and `ρ + μ + d > 0`.
theorem transferMatrix_isNonsingularMMatrix (hσ : 0 ≤ p.σ) (h₁ : 0 < p.σ + p.δ + p.μ)
    (h₂ : 0 < p.ρ + p.μ + p.d) : (transferMatrix p).IsNonsingularMMatrix := by
  refine ⟨fun i j hij => ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [transferMatrix, hσ] at hij ⊢
  · rw [MathlibExt.Biology.Dynamics.PlanarStability.isHurwitz_iff_trace_neg_and_det_pos]
    simp [transferMatrix, Matrix.trace_fin_two, Matrix.det_fin_two]
    constructor <;> nlinarith

private theorem transferMatrix_inv (h₁ : p.σ + p.δ + p.μ ≠ 0) (h₂ : p.ρ + p.μ + p.d ≠ 0) :
    (transferMatrix p)⁻¹ = !![(p.σ + p.δ + p.μ)⁻¹, 0;
      p.σ / ((p.σ + p.δ + p.μ) * (p.ρ + p.μ + p.d)), (p.ρ + p.μ + p.d)⁻¹] := by
  refine Matrix.inv_eq_right_inv ?_
  rw [transferMatrix, Matrix.mul_fin_two, Matrix.one_fin_two]
  ext i j
  fin_cases i <;> fin_cases j
  · simp [h₁]
  · simp
  · simp
    field_simp
    ring
  · simp [h₂]

-- The next-generation matrix is `F V⁻¹ = [[R₀, β μ / ((μ + ν₀) (ρ + μ + d))], [0, 0]]`, for
-- `σ + δ + μ ≠ 0` and `ρ + μ + d ≠ 0`.
theorem newInfectionMatrix_mul_inv (h₁ : p.σ + p.δ + p.μ ≠ 0) (h₂ : p.ρ + p.μ + p.d ≠ 0) :
    newInfectionMatrix p * (transferMatrix p)⁻¹ =
      !![R0 p, p.β * p.μ / ((p.μ + p.ν₀) * (p.ρ + p.μ + p.d)); 0, 0] := by
  rw [transferMatrix_inv h₁ h₂, newInfectionMatrix, Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [R0] <;> field_simp

-- The spectral radius of `F V⁻¹ = [[R₀, β μ / ((μ + ν₀) (ρ + μ + d))], [0, 0]]`, whose
-- eigenvalues are `R₀` and `0`, is `R₀`, for `β, ε, μ, σ ≥ 0`, `μ + ν₀ > 0`, `σ + δ + μ > 0` and
-- `ρ + μ + d > 0`.
theorem R0_eq (hβ : 0 ≤ p.β) (hε : 0 ≤ p.ε) (hμ : 0 ≤ p.μ) (hσ : 0 ≤ p.σ)
    (hμν : 0 < p.μ + p.ν₀) (h₁ : 0 < p.σ + p.δ + p.μ) (h₂ : 0 < p.ρ + p.μ + p.d) :
    NextGenerationMatrix.R0 (newInfectionMatrix p) (transferMatrix p) = R0 p := by
  set r := R0 p with hr
  set s := p.β * p.μ / ((p.μ + p.ν₀) * (p.ρ + p.μ + p.d))
  have hr0 : 0 ≤ r := by
    rw [hr, R0]
    positivity
  have hspec : spectrum ℂ ((!![r, s; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ).map (algebraMap ℝ ℂ)) =
      {((r : ℝ) : ℂ), 0} := by
    ext z
    rw [MathlibExt.Biology.Dynamics.PlanarStability.mem_spectrum_iff_isCharRoot,
      MathlibExt.Biology.Dynamics.PlanarStability.IsCharRoot, Matrix.trace_fin_two,
      Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one, Set.mem_insert_iff, Set.mem_singleton_iff]
    have e : z ^ 2 - ((r + 0 : ℝ) : ℂ) * z + ((r * 0 - s * 0 : ℝ) : ℂ) =
        z * (z - ((r : ℝ) : ℂ)) := by
      push_cast
      ring
    rw [e, mul_eq_zero, sub_eq_zero, or_comm]
  rw [NextGenerationMatrix.R0, newInfectionMatrix_mul_inv h₁.ne' h₂.ne', spectralRadius,
    quasispectrum_eq_spectrum_union_zero, hspec, Set.union_singleton,
    Set.insert_eq_of_mem (by simp), iSup_insert, iSup_singleton]
  simp only [nnNorm_zero, ENNReal.coe_zero, zero_le, sup_of_le_left]
  rw [ENNReal.coe_toReal, coe_nnNorm, Complex.norm_real, Real.norm_of_nonneg hr0]

-- `F - V` is Hurwitz iff `R₀ < 1` (the next-generation threshold), for `β, ε, μ, σ ≥ 0`,
-- `μ + ν₀ > 0`, `σ + δ + μ > 0` and `ρ + μ + d > 0`.
theorem isHurwitz_iff (hβ : 0 ≤ p.β) (hε : 0 ≤ p.ε) (hμ : 0 ≤ p.μ) (hσ : 0 ≤ p.σ)
    (hμν : 0 < p.μ + p.ν₀) (h₁ : 0 < p.σ + p.δ + p.μ) (h₂ : 0 < p.ρ + p.μ + p.d) :
    (newInfectionMatrix p - transferMatrix p).IsHurwitz ↔ R0 p < 1 := by
  rw [NextGenerationMatrix.isHurwitz_sub_iff_R0_lt_one (newInfectionMatrix_nonneg hβ hε hμ hμν)
    (transferMatrix_isNonsingularMMatrix hσ h₁ h₂), R0_eq hβ hε hμ hσ hμν h₁ h₂]

-- `F - V` has an eigenvalue with positive real part iff `R₀ > 1`, for `β, ε, μ, σ ≥ 0`,
-- `μ + ν₀ > 0`, `σ + δ + μ > 0` and `ρ + μ + d > 0`.
theorem exists_re_pos_iff (hβ : 0 ≤ p.β) (hε : 0 ≤ p.ε) (hμ : 0 ≤ p.μ) (hσ : 0 ≤ p.σ)
    (hμν : 0 < p.μ + p.ν₀) (h₁ : 0 < p.σ + p.δ + p.μ) (h₂ : 0 < p.ρ + p.μ + p.d) :
    (∃ μ ∈ spectrum ℂ ((newInfectionMatrix p - transferMatrix p).map (algebraMap ℝ ℂ)),
      0 < μ.re) ↔ 1 < R0 p := by
  rw [NextGenerationMatrix.exists_re_pos_iff_one_lt_R0 (newInfectionMatrix_nonneg hβ hε hμ hμν)
    (transferMatrix_isNonsingularMMatrix hσ h₁ h₂), R0_eq hβ hε hμ hσ hμν h₁ h₂]

/-! #### The information index -/

-- The memory kernel `s ↦ a e^{-a s}` on `(0, ∞)` has total weight `1`, for `a > 0`.
private theorem integral_memoryKernel {a : ℝ} (ha : 0 < a) :
    ∫ s in Ioi (0 : ℝ), a * Real.exp (-(a * s)) = 1 := by
  rw [MeasureTheory.integral_const_mul]
  have h := integral_exp_mul_Ioi (a := -a) (neg_lt_zero.2 ha) 0
  simp only [neg_mul, mul_zero, Real.exp_zero] at h
  rw [h]
  field_simp

-- The memory kernel `s ↦ a e^{-a s}` has mean `1 / a`, for `a > 0`.
private theorem integral_mul_memoryKernel {a : ℝ} (ha : 0 < a) :
    ∫ s in Ioi (0 : ℝ), s * (a * Real.exp (-(a * s))) = 1 / a := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := a) two_pos ha
  norm_num [Real.Gamma_two] at h
  have e : (fun s : ℝ => s * (a * Real.exp (-(a * s)))) =
      fun s => a * (s * Real.exp (-(a * s))) := by
    funext s
    ring
  rw [e, MeasureTheory.integral_const_mul, h]
  field_simp

-- `τ ↦ I τ e^{a τ}` is integrable on every `(-∞, c]` for `a > 0` and continuous bounded `I`.
private theorem integrableOn_mul_exp {a : ℝ} (ha : 0 < a) {I : ℝ → ℝ} (hI : Continuous I)
    {B : ℝ} (hB : ∀ τ, |I τ| ≤ B) (c : ℝ) :
    MeasureTheory.IntegrableOn (fun τ => I τ * Real.exp (a * τ)) (Iic c) := by
  refine MeasureTheory.Integrable.mono' ((integrableOn_exp_mul_Iic ha c).const_mul B)
    (hI.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
    (Filter.Eventually.of_forall fun τ => ?_)
  rw [Real.norm_eq_abs, abs_mul, Real.abs_exp]
  exact mul_le_mul_of_nonneg_right (hB τ) (Real.exp_pos _).le

-- **The linear chain trick.** For `a > 0` and a continuous bounded prevalence history `I`, the
-- information index has derivative `M' = a (k I - M)`.
theorem hasDerivAt_informationIndex {a k : ℝ} (ha : 0 < a) {I : ℝ → ℝ} (hI : Continuous I)
    {B : ℝ} (hB : ∀ τ, |I τ| ≤ B) (t : ℝ) :
    HasDerivAt (informationIndex a k I) (a * (k * I t - informationIndex a k I t)) t := by
  set g : ℝ → ℝ := fun τ => I τ * Real.exp (a * τ) with hg
  have hgc : Continuous g := hI.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  set J : ℝ → ℝ := fun u => ∫ τ in Iic u, g τ with hJ
  have hM : informationIndex a k I = fun u => a * k * Real.exp (-(a * u)) * J u := by
    funext u
    have e : (fun τ => k * I τ * (a * Real.exp (-(a * (u - τ))))) =
        fun τ => a * k * Real.exp (-(a * u)) * g τ := by
      funext τ
      simp only [hg]
      rw [show -(a * (u - τ)) = -(a * u) + a * τ by ring, Real.exp_add]
      ring
    simp only [informationIndex, e, MeasureTheory.integral_const_mul, hJ]
  have hJeq : J = fun u => J 0 + ∫ τ in (0 : ℝ)..u, g τ := by
    funext u
    have h := intervalIntegral.integral_Iic_sub_Iic (integrableOn_mul_exp ha hI hB 0)
      (integrableOn_mul_exp ha hI hB u)
    simp only [hJ]
    linarith
  have hJd : HasDerivAt J (g t) t := by
    rw [hJeq]
    exact (intervalIntegral.integral_hasDerivAt_right (hgc.intervalIntegrable 0 t)
      (hgc.stronglyMeasurableAtFilter _ _) hgc.continuousAt).const_add _
  have hE : HasDerivAt (fun u => a * k * Real.exp (-(a * u)))
      (a * k * (Real.exp (-(a * t)) * (-a))) t := by
    have := ((hasDerivAt_id t).const_mul a).neg.exp
    simpa using this.const_mul (a * k)
  rw [hM]
  refine (hE.mul hJd).congr_deriv ?_
  simp only [hg]
  have h1 : Real.exp (-(a * t)) * Real.exp (a * t) = 1 := by
    rw [← Real.exp_add]
    simp
  linear_combination (a * k * I t) * h1

/-! #### Scalar differential inequalities -/

-- A differential inequality `u' ≤ κ (A - u)` on `[t₁, t₂]` gives
-- `u t - A ≤ (u t₁ - A) e^{-κ (t - t₁)}` there (Grönwall).
private theorem sub_le_mul_exp_of_hasDerivAt {u u' : ℝ → ℝ} {κ A t₁ t₂ : ℝ}
    (hu : ∀ t ∈ Icc t₁ t₂, HasDerivAt u (u' t) t)
    (hb : ∀ t ∈ Icc t₁ t₂, u' t ≤ κ * (A - u t)) :
    ∀ t ∈ Icc t₁ t₂, u t - A ≤ (u t₁ - A) * Real.exp (-κ * (t - t₁)) := by
  intro t ht
  have h := le_gronwallBound_of_liminf_deriv_right_le (f := fun s => u s - A) (f' := u')
    (δ := u t₁ - A) (K := -κ) (ε := 0) (a := t₁) (b := t₂)
    (fun s hs => ((hu s hs).sub_const A).continuousAt.continuousWithinAt)
    (fun s hs _r hr =>
      ((hu s ⟨hs.1, hs.2.le⟩).sub_const A).hasDerivWithinAt.liminf_right_slope_le hr)
    le_rfl (fun s hs => by have := hb s ⟨hs.1, hs.2.le⟩; linarith) t ht
  rwa [gronwallBound_ε0] at h

-- `u' ≤ κ (A - u)` on `[t₁, t₂]` with `κ ≥ 0` keeps `u ≤ max (u t₁) A` there.
private theorem le_max_of_hasDerivAt {u u' : ℝ → ℝ} {κ A t₁ t₂ : ℝ} (hκ : 0 ≤ κ)
    (hu : ∀ t ∈ Icc t₁ t₂, HasDerivAt u (u' t) t)
    (hb : ∀ t ∈ Icc t₁ t₂, u' t ≤ κ * (A - u t)) :
    ∀ t ∈ Icc t₁ t₂, u t ≤ max (u t₁) A := by
  intro t ht
  have h := sub_le_mul_exp_of_hasDerivAt hu hb t ht
  have he : Real.exp (-κ * (t - t₁)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [ht.1])
  have he0 : 0 < Real.exp (-κ * (t - t₁)) := Real.exp_pos _
  rcases le_total (u t₁) A with h1 | h1
  · rw [max_eq_right h1]
    nlinarith
  · rw [max_eq_left h1]
    nlinarith

-- `κ (A - u) ≤ u'` on `[t₁, t₂]` with `κ ≥ 0` keeps `u ≥ min (u t₁) A` there.
private theorem min_le_of_hasDerivAt {u u' : ℝ → ℝ} {κ A t₁ t₂ : ℝ} (hκ : 0 ≤ κ)
    (hu : ∀ t ∈ Icc t₁ t₂, HasDerivAt u (u' t) t)
    (hb : ∀ t ∈ Icc t₁ t₂, κ * (A - u t) ≤ u' t) :
    ∀ t ∈ Icc t₁ t₂, min (u t₁) A ≤ u t := by
  intro t ht
  have h := le_max_of_hasDerivAt (u := fun s => -u s) (u' := fun s => -u' s) (A := -A) hκ
    (fun s hs => (hu s hs).neg) (fun s hs => by have := hb s hs; linarith) t ht
  rw [max_neg_neg] at h
  linarith

-- `u' ≤ κ (A - u)` for `t ≥ T₁` with `κ > 0` gives `u ≤ A + η` eventually, for every `η > 0`.
private theorem eventually_le_of_hasDerivAt {u u' : ℝ → ℝ} {κ A T₁ : ℝ} (hκ : 0 < κ)
    (hu : ∀ t, T₁ ≤ t → HasDerivAt u (u' t) t) (hb : ∀ t, T₁ ≤ t → u' t ≤ κ * (A - u t))
    {η : ℝ} (hη : 0 < η) : ∀ᶠ t in atTop, u t ≤ A + η := by
  have hlim : Tendsto (fun t => (u T₁ - A) * Real.exp (-κ * (t - T₁))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => κ * (t + -T₁)) atTop atTop :=
      (tendsto_atTop_add_const_right _ _ tendsto_id).const_mul_atTop hκ
    have h2 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul (u T₁ - A)
    simpa [Function.comp_def, neg_mul, sub_eq_add_neg] using h2
  filter_upwards [hlim.eventually (gt_mem_nhds hη), eventually_ge_atTop T₁] with t ht htT
  have := sub_le_mul_exp_of_hasDerivAt (t₁ := T₁) (t₂ := t) (fun s hs => hu s hs.1)
    (fun s hs => hb s hs.1) t ⟨htT, le_rfl⟩
  linarith

/-! #### Solutions: positivity, the region `Ω` and its attraction -/

-- Along a differentiable curve, the total population has derivative `N(x')`.
theorem hasDerivAt_totalPopulation {x : ℝ → Fin 6 → ℝ} {x' : Fin 6 → ℝ} {t : ℝ}
    (hx : HasDerivAt x x' t) :
    HasDerivAt (fun u => totalPopulation (x u)) (totalPopulation x') t := by
  have h := hasDerivAt_pi.1 hx
  simp only [totalPopulation]
  exact ((((h 0).add (h 1)).add (h 2)).add (h 3)).add (h 4)

-- The vector field with the total population `N` replaced by `max N c` in the force of
-- infection; it agrees with `field` where `N ≥ c`, and is locally Lipschitz for `c > 0`.
private noncomputable def clampedField (p : Parameters) (c : ℝ) (x : Fin 6 → ℝ) : Fin 6 → ℝ :=
  ![p.Λ - p.β * (p.ε * x 2 + x 3) * x 0 * (max (totalPopulation x) c)⁻¹ -
      (p.ν₀ + p.b * x 5) * x 0 + p.φ * x 4 - p.μ * x 0,
    (p.ν₀ + p.b * x 5) * x 0 - p.μ * x 1,
    p.β * (p.ε * x 2 + x 3) * x 0 * (max (totalPopulation x) c)⁻¹ - (p.σ + p.δ + p.μ) * x 2,
    p.σ * x 2 - (p.ρ + p.μ + p.d) * x 3,
    p.δ * x 2 + p.ρ * x 3 - (p.φ + p.μ) * x 4,
    p.a * (p.k * x 3 - x 5)]

-- Where `N ≥ c`, the clamped field is the vector field.
private theorem clampedField_eq (p : Parameters) {c : ℝ} {x : Fin 6 → ℝ}
    (h : c ≤ totalPopulation x) : clampedField p c x = field p x := by
  funext i
  fin_cases i <;> simp [clampedField, field, forceOfInfection, max_eq_left h] <;> ring

-- `u ↦ 1 / max u c` is Lipschitz, with constant `1 / c²`, for `c > 0`.
private theorem locallyLipschitz_inv_max {c : ℝ} (hc : 0 < c) :
    LocallyLipschitz fun u : ℝ => (max u c)⁻¹ := by
  have hK : LipschitzWith (Real.toNNReal (c⁻¹ ^ 2)) fun u : ℝ => (max u c)⁻¹ := by
    refine LipschitzWith.of_dist_le_mul fun u v => ?_
    have hu : c ≤ max u c := le_max_right _ _
    have hv : c ≤ max v c := le_max_right _ _
    have hu0 : 0 < max u c := hc.trans_le hu
    have hv0 : 0 < max v c := hc.trans_le hv
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
    rw [inv_sub_inv hu0.ne' hv0.ne', abs_div, abs_of_pos (mul_pos hu0 hv0)]
    rw [div_le_iff₀ (mul_pos hu0 hv0)]
    have h1 : |max v c - max u c| ≤ |u - v| := by
      rw [abs_sub_comm]
      exact abs_max_sub_max_le_abs u v c
    have h2 : c ^ 2 ≤ max u c * max v c := by nlinarith
    have h3 : c⁻¹ ^ 2 * c ^ 2 = 1 := by field_simp
    calc |max v c - max u c| ≤ |u - v| := h1
      _ = c⁻¹ ^ 2 * |u - v| * c ^ 2 := by
        rw [mul_assoc, mul_comm (|u - v|), ← mul_assoc, h3, one_mul]
      _ ≤ c⁻¹ ^ 2 * |u - v| * (max u c * max v c) := by gcongr
  exact hK.locallyLipschitz

-- The clamped field is locally Lipschitz for `c > 0`: a polynomial in the state and in
-- `1 / max N c`.
private theorem locallyLipschitz_clampedField (p : Parameters) {c : ℝ} (hc : 0 < c) :
    LocallyLipschitz (clampedField p c) := by
  let Φ : (Fin 6 → ℝ) × ℝ → Fin 6 → ℝ := fun q =>
    ![p.Λ - p.β * (p.ε * q.1 2 + q.1 3) * q.1 0 * q.2 - (p.ν₀ + p.b * q.1 5) * q.1 0 +
        p.φ * q.1 4 - p.μ * q.1 0,
      (p.ν₀ + p.b * q.1 5) * q.1 0 - p.μ * q.1 1,
      p.β * (p.ε * q.1 2 + q.1 3) * q.1 0 * q.2 - (p.σ + p.δ + p.μ) * q.1 2,
      p.σ * q.1 2 - (p.ρ + p.μ + p.d) * q.1 3,
      p.δ * q.1 2 + p.ρ * q.1 3 - (p.φ + p.μ) * q.1 4,
      p.a * (p.k * q.1 3 - q.1 5)]
  have hΦ : ContDiff ℝ 1 Φ := by
    refine contDiff_pi.2 fun i => ?_
    fin_cases i <;>
      simp only [Φ, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val] <;>
      fun_prop
  have hN : LocallyLipschitz totalPopulation := by
    have : ContDiff ℝ 1 totalPopulation := by
      unfold totalPopulation
      fun_prop
    exact this.locallyLipschitz
  have hw : LocallyLipschitz fun x : Fin 6 → ℝ => (max (totalPopulation x) c)⁻¹ :=
    (locallyLipschitz_inv_max hc).comp hN
  have e : clampedField p c = Φ ∘ fun x => (x, (max (totalPopulation x) c)⁻¹) := rfl
  rw [e]
  exact hΦ.locallyLipschitz.comp (LocallyLipschitz.id.prodMk hw)

-- The boundary sign of the clamped field, for admissible parameters and `c > 0`: at a
-- nonnegative state whose `i`-th coordinate vanishes, the `i`-th component is nonnegative.
private theorem clampedField_nonneg (hp : p.IsAdmissible) {c : ℝ} (hc : 0 < c) (y : Fin 6 → ℝ)
    (hy : ∀ s, 0 ≤ y s) (i : Fin 6) (hi : y i = 0) : 0 ≤ clampedField p c y i := by
  have hw : 0 < (max (totalPopulation y) c)⁻¹ := inv_pos.2 (lt_max_of_lt_right hc)
  have hΛ := hp.Λ_pos
  have hβ := hp.β_pos
  have hν := hp.ν₀_pos
  have hb := hp.b_pos
  have hσ := hp.σ_pos
  have hδ := hp.δ_pos
  have hρ := hp.ρ_pos
  have hφ := hp.φ_pos
  have ha := hp.a_pos
  have hk := hp.k_pos
  fin_cases i
  · have h' : y 0 = 0 := hi
    change 0 ≤ p.Λ - p.β * (p.ε * y 2 + y 3) * y 0 * (max (totalPopulation y) c)⁻¹ -
      (p.ν₀ + p.b * y 5) * y 0 + p.φ * y 4 - p.μ * y 0
    rw [h']
    nlinarith [mul_nonneg hφ.le (hy 4)]
  · have h' : y 1 = 0 := hi
    change 0 ≤ (p.ν₀ + p.b * y 5) * y 0 - p.μ * y 1
    rw [h', mul_zero, sub_zero]
    exact mul_nonneg (add_nonneg hν.le (mul_nonneg hb.le (hy 5))) (hy 0)
  · have h' : y 2 = 0 := hi
    change 0 ≤ p.β * (p.ε * y 2 + y 3) * y 0 * (max (totalPopulation y) c)⁻¹ -
      (p.σ + p.δ + p.μ) * y 2
    rw [h', mul_zero, mul_zero, zero_add, sub_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg hβ.le (hy 3)) (hy 0)) hw.le
  · have h' : y 3 = 0 := hi
    change 0 ≤ p.σ * y 2 - (p.ρ + p.μ + p.d) * y 3
    rw [h', mul_zero, sub_zero]
    exact mul_nonneg hσ.le (hy 2)
  · have h' : y 4 = 0 := hi
    change 0 ≤ p.δ * y 2 + p.ρ * y 3 - (p.φ + p.μ) * y 4
    rw [h', mul_zero, sub_zero]
    exact add_nonneg (mul_nonneg hδ.le (hy 2)) (mul_nonneg hρ.le (hy 3))
  · have h' : y 5 = 0 := hi
    change 0 ≤ p.a * (p.k * y 3 - y 5)
    rw [h', sub_zero]
    exact mul_nonneg ha.le (mul_nonneg hk.le (hy 3))

-- Along a solution on `[0, T]` (two-sided derivatives at every `t ∈ [0, T]`) that starts with
-- nonnegative compartments and index and positive total population `N(0)`, for admissible
-- parameters, every compartment and the index stay nonnegative and the total population stays
-- at least `min N(0) (Λ / (μ + d))`.
theorem nonneg_of_hasDerivAt (hp : p.IsAdmissible) {x : ℝ → Fin 6 → ℝ} {T : ℝ}
    (hx : ∀ t ∈ Icc 0 T, HasDerivAt x (field p (x t)) t) (h0 : ∀ i, 0 ≤ x 0 i)
    (hN0 : 0 < totalPopulation (x 0)) :
    ∀ t ∈ Icc 0 T, (∀ i, 0 ≤ x t i) ∧
      min (totalPopulation (x 0)) (p.Λ / (p.μ + p.d)) ≤ totalPopulation (x t) := by
  set c := min (totalPopulation (x 0)) (p.Λ / (p.μ + p.d)) with hc_def
  have hμd : 0 < p.μ + p.d := add_pos hp.μ_pos hp.d_pos
  have hc : 0 < c := lt_min hN0 (div_pos hp.Λ_pos hμd)
  have hcont : ContinuousOn x (Icc 0 T) := fun t ht =>
    (hx t ht).continuousAt.continuousWithinAt
  let K : Set (Fin 6 → ℝ) := {y | (∀ i, 0 ≤ y i) ∧ c ≤ totalPopulation y}
  have hK : IsClosed K := by
    have h1 : IsClosed {y : Fin 6 → ℝ | ∀ i, 0 ≤ y i} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    have h2 : IsClosed {y : Fin 6 → ℝ | c ≤ totalPopulation y} :=
      isClosed_le continuous_const (by unfold totalPopulation; fun_prop)
    exact h1.inter h2
  let s : Set ℝ := x ⁻¹' K
  have hs : IsClosed (s ∩ Icc 0 T) := by
    rw [inter_comm]
    exact hcont.preimage_isClosed_of_isClosed isClosed_Icc hK
  have hsub : Icc 0 T ⊆ s := by
    refine hs.Icc_subset_of_forall_mem_nhdsWithin ⟨h0, min_le_left _ _⟩ ?_
    rintro t ⟨⟨hnn, hct⟩, ht0, htT⟩
    have htI : t ∈ Icc 0 T := ⟨ht0, htT.le⟩
    have hNt : ContinuousAt (fun u => totalPopulation (x u)) t :=
      (hasDerivAt_totalPopulation (hx t htI)).continuousAt
    have hct' : c / 2 < totalPopulation (x t) := by linarith
    have hev : ∀ᶠ u in 𝓝 t, c / 2 < totalPopulation (x u) :=
      hNt.eventually (lt_mem_nhds hct')
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
    set δ := min (ε / 2) (T - t) with hδ_def
    have hδ : 0 < δ := lt_min (by linarith) (by linarith)
    have hδ₁ : δ ≤ ε / 2 := min_le_left _ _
    have hδ₂ : δ ≤ T - t := min_le_right _ _
    have hI : ∀ u ∈ Icc t (t + δ), u ∈ Icc 0 T ∧ c / 2 < totalPopulation (x u) := by
      rintro u ⟨hu1, hu2⟩
      refine ⟨⟨ht0.trans hu1, by linarith⟩, hball ?_⟩
      rw [Real.dist_eq, abs_of_nonneg (by linarith)]
      linarith
    have hxG : ∀ u ∈ Icc t (t + δ), HasDerivAt x (clampedField p (c / 2) (x u)) u := by
      intro u hu
      rw [clampedField_eq p (hI u hu).2.le]
      exact hx u (hI u hu).1
    have hpos : ∀ u ∈ Icc t (t + δ), ∀ i, 0 ≤ x u i := fun u hu =>
      MetaMathlibExt.orthant_invariant_of_boundary_nonneg
        (locallyLipschitz_clampedField p (half_pos hc))
        (fun y hy i hi => clampedField_nonneg hp (half_pos hc) y hy i hi) (convex_Icc t (t + δ))
        hxG ⟨le_rfl, by linarith⟩ hnn u hu hu.1
    have hlow : ∀ u ∈ Icc t (t + δ),
        min (totalPopulation (x t)) (p.Λ / (p.μ + p.d)) ≤ totalPopulation (x u) :=
      min_le_of_hasDerivAt (κ := p.μ + p.d) hμd.le
        (fun u hu => hasDerivAt_totalPopulation (hx u (hI u hu).1)) fun u hu => by
          rw [totalPopulation_field]
          have h := hpos u hu
          have hIN : x u 3 ≤ totalPopulation (x u) := by
            unfold totalPopulation
            linarith [h 0, h 1, h 2, h 4]
          have e : (p.μ + p.d) * (p.Λ / (p.μ + p.d)) = p.Λ := by field_simp
          nlinarith [hp.d_pos]
    refine mem_of_superset (Ioo_mem_nhdsGT (show t < t + δ by linarith)) fun u hu => ?_
    exact ⟨hpos u ⟨hu.1.le, hu.2.le⟩,
      le_trans (le_min hct (min_le_right _ _)) (hlow u ⟨hu.1.le, hu.2.le⟩)⟩
  exact fun t ht => hsub ht

-- `Ω` is positively invariant: for admissible parameters, a solution on `[0, T]` (two-sided
-- derivatives at every `t ∈ [0, T]`) that starts in `Ω` stays in `Ω`.
theorem mapsTo_feasibleRegion (hp : p.IsAdmissible) {x : ℝ → Fin 6 → ℝ} {T : ℝ}
    (hx : ∀ t ∈ Icc 0 T, HasDerivAt x (field p (x t)) t) (h0 : x 0 ∈ feasibleRegion p) :
    ∀ t ∈ Icc 0 T, x t ∈ feasibleRegion p := by
  obtain ⟨hnn0, hM0, hNlow0, hNup0⟩ := h0
  have hμd : 0 < p.μ + p.d := add_pos hp.μ_pos hp.d_pos
  have hΛμd : p.Λ / p.μ * (p.μ / (p.μ + p.d)) = p.Λ / (p.μ + p.d) := by
    field_simp [hp.μ_pos.ne']
  rw [hΛμd] at hNlow0
  have hN0 : 0 < totalPopulation (x 0) := lt_of_lt_of_le (div_pos hp.Λ_pos hμd) hNlow0
  have hpos := nonneg_of_hasDerivAt hp hx hnn0 hN0
  intro t ht
  obtain ⟨hnn, hlow⟩ := hpos t ht
  have hsub : ∀ s ∈ Icc 0 t, s ∈ Icc 0 T := fun s hs => ⟨hs.1, hs.2.trans ht.2⟩
  have hup : ∀ s ∈ Icc 0 t, totalPopulation (x s) ≤ p.Λ / p.μ := by
    intro s hs
    have h := le_max_of_hasDerivAt (u := fun s => totalPopulation (x s)) (κ := p.μ)
      (A := p.Λ / p.μ) hp.μ_pos.le
      (fun s hs => hasDerivAt_totalPopulation (hx s (hsub s hs))) (fun s hs => by
        rw [totalPopulation_field]
        have h3 := (hpos s (hsub s hs)).1 3
        have e : p.μ * (p.Λ / p.μ) = p.Λ := by field_simp [hp.μ_pos.ne']
        nlinarith [hp.d_pos]) s hs
    rwa [max_eq_right hNup0] at h
  refine ⟨hnn, ?_, ?_, hup t ⟨ht.1, le_rfl⟩⟩
  · have h := le_max_of_hasDerivAt (u := fun s => x s 5) (κ := p.a) (A := p.k * (p.Λ / p.μ))
      hp.a_pos.le (fun s hs => hasDerivAt_pi.1 (hx s (hsub s hs)) 5) (fun s hs => by
        have hn := (hpos s (hsub s hs)).1
        have hIN : x s 3 ≤ p.Λ / p.μ := by
          have := hup s hs
          unfold totalPopulation at this
          linarith [hn 0, hn 1, hn 2, hn 4]
        have hkI := mul_le_mul_of_nonneg_left hIN hp.k_pos.le
        simp only [field]
        simp
        nlinarith [mul_nonneg hp.a_pos.le (sub_nonneg.2 hkI)]) t ⟨ht.1, le_rfl⟩
    rwa [max_eq_right hM0] at h
  · rw [hΛμd]
    exact le_trans (le_min hNlow0 le_rfl) hlow

-- `Ω` attracts the solutions on `[0, ∞)` (two-sided derivatives at every `t ≥ 0`) that start
-- with nonnegative compartments and index and positive total population, for admissible
-- parameters: for every `η > 0`, eventually every compartment and the index are nonnegative,
-- `M ≤ k Ñ + η` and `Ñ μ / (μ + d) - η ≤ N ≤ Ñ + η`, where `Ñ = Λ / μ`.
theorem eventually_near_feasibleRegion (hp : p.IsAdmissible) {x : ℝ → Fin 6 → ℝ}
    (hx : ∀ t, 0 ≤ t → HasDerivAt x (field p (x t)) t) (h0 : ∀ i, 0 ≤ x 0 i)
    (hN0 : 0 < totalPopulation (x 0)) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ t in atTop, (∀ i, 0 ≤ x t i) ∧ x t 5 ≤ p.k * (p.Λ / p.μ) + η ∧
      p.Λ / p.μ * (p.μ / (p.μ + p.d)) - η ≤ totalPopulation (x t) ∧
      totalPopulation (x t) ≤ p.Λ / p.μ + η := by
  have hμd : 0 < p.μ + p.d := add_pos hp.μ_pos hp.d_pos
  have hΛμd : p.Λ / p.μ * (p.μ / (p.μ + p.d)) = p.Λ / (p.μ + p.d) := by
    field_simp [hp.μ_pos.ne']
  have hnn : ∀ t, 0 ≤ t → ∀ i, 0 ≤ x t i := fun t ht =>
    (nonneg_of_hasDerivAt hp (T := t) (fun s hs => hx s hs.1) h0 hN0 t ⟨ht, le_rfl⟩).1
  have hIN : ∀ t, 0 ≤ t → x t 3 ≤ totalPopulation (x t) := by
    intro t ht
    have h := hnn t ht
    unfold totalPopulation
    linarith [h 0, h 1, h 2, h 4]
  have hNup : ∀ θ, 0 < θ → ∀ᶠ t in atTop, totalPopulation (x t) ≤ p.Λ / p.μ + θ := fun θ hθ =>
    eventually_le_of_hasDerivAt (T₁ := 0) hp.μ_pos
      (fun t ht => hasDerivAt_totalPopulation (hx t ht)) (fun t ht => by
        rw [totalPopulation_field]
        have h3 := hnn t ht 3
        have e : p.μ * (p.Λ / p.μ) = p.Λ := by field_simp [hp.μ_pos.ne']
        nlinarith [hp.d_pos]) hθ
  have hNlow : ∀ᶠ t in atTop, -totalPopulation (x t) ≤ -(p.Λ / (p.μ + p.d)) + η :=
    eventually_le_of_hasDerivAt (u := fun t => -totalPopulation (x t)) (T₁ := 0) hμd
      (fun t ht => (hasDerivAt_totalPopulation (hx t ht)).neg) (fun t ht => by
        rw [totalPopulation_field]
        have h := hIN t ht
        have e : (p.μ + p.d) * (p.Λ / (p.μ + p.d)) = p.Λ := by field_simp
        nlinarith [hp.d_pos]) hη
  have hk := hp.k_pos
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.1 (hNup (η / (2 * p.k)) (by positivity))
  have hM : ∀ᶠ t in atTop, x t 5 ≤ p.k * (p.Λ / p.μ) + η / 2 + η / 2 :=
    eventually_le_of_hasDerivAt (u := fun t => x t 5) (T₁ := max T₁ 0) hp.a_pos
      (fun t ht => hasDerivAt_pi.1 (hx t ((le_max_right _ _).trans ht)) 5) (fun t ht => by
        have ht0 : 0 ≤ t := (le_max_right _ _).trans ht
        have h1 := hT₁ t ((le_max_left _ _).trans ht)
        have h2 := hIN t ht0
        have e : p.k * (η / (2 * p.k)) = η / 2 := by field_simp
        have hkI := mul_le_mul_of_nonneg_left (h2.trans h1) hk.le
        rw [mul_add, e] at hkI
        simp only [field]
        simp
        nlinarith [mul_nonneg hp.a_pos.le (sub_nonneg.2 hkI)]) (half_pos hη)
  filter_upwards [eventually_ge_atTop 0, hNup η hη, hNlow, hM] with t ht h1 h2 h3
  refine ⟨hnn t ht, by linarith, by rw [hΛμd]; linarith, h1⟩

end Proofs

/-! ### The statement -/

/-- **Invariant region, disease-free equilibrium and basic reproduction number of the carrier model
with information-dependent vaccination.** Let the parameters `p` be admissible
(`Parameters.IsAdmissible`: every parameter positive and `ε ≥ 1`), and write `Ñ = Λ / μ`,
`N = S + V + C + I + R` for the total population (`totalPopulation`), `Ω` for the region
`feasibleRegion p`, `E₀ = (S₀, V₀, 0, 0, 0, 0)` for the disease-free equilibrium `dfe p`,
`ℱ = (λ S, 0)` for the new infections (`newInfections`) and
`𝒱 = ((σ + δ + μ) C, -σ C + (ρ + μ + d) I)` for the other transfers (`transfers`) in the infected
compartments `(C, I)`, `F = (β μ / (μ + ν₀)) [[ε, 1], [0, 0]]` (`newInfectionMatrix`) and
`V = [[σ + δ + μ, 0], [-σ, ρ + μ + d]]` (`transferMatrix`). Then:

1. the memory kernel `s ↦ a e^{-a s}` of the information index has total weight `1` and mean
   `1 / a` on `(0, ∞)`;
2. (linear chain trick) for every continuous bounded prevalence history `I`, the information index
   `M(t) = ∫_{-∞}^t k I(τ) a e^{-a (t - τ)} dτ` (`informationIndex`) satisfies `M' = a (k I - M)`,
   the last equation of the model (`field`);
3. `Ω` is positively invariant: a solution on `[0, T]`, with two-sided derivatives at every
   `t ∈ [0, T]`, that starts in `Ω` stays in `Ω`;
4. `Ω` attracts every solution on `[0, ∞)`, with two-sided derivatives at every `t ≥ 0`, that
   starts with nonnegative compartments and index and `N > 0`: for every `η > 0`, eventually every
   compartment and the index are nonnegative, `M ≤ k Ñ + η` and `Ñ μ / (μ + d) - η ≤ N ≤ Ñ + η`;
5. the equilibria with no carriers and no infectious individuals are exactly `E₀`;
6. the infected components of the vector field are `C' = ℱ₁ - 𝒱₁` and `I' = ℱ₂ - 𝒱₂`; `F` and `V`
   are the Jacobians of `ℱ` and `𝒱` in `(C, I)` at `E₀`; `F` is entrywise nonnegative and `V` is a
   nonsingular M-matrix;
7. the basic reproduction number, the spectral radius of the next-generation matrix `F V⁻¹`
   (`NextGenerationMatrix.R0`), is `R₀ = β μ / ((μ + ν₀) (σ + δ + μ)) * (ε + σ / (ρ + μ + d))`
   (`R0`).

None of `E₀`, `ℱ`, `𝒱`, `F`, `V` and `R₀` involves the behavioural parameters `b`, `k` and `a`.

Source: B. Buonomo, A. d'Onofrio, S. M. Kassa and Y. H. Workineh, *Modeling the effects of
information-dependent vaccination behavior on meningitis transmission*, Math. Methods Appl. Sci.
45 (2022) 732–748 (preprint arXiv:2005.11823): the model (10), with the information index (4),
the information (8), the memory kernel (9) and the linear chain trick (Section 2); Proposition 1
and its proof, the disease-free equilibrium (13), the next-generation computation of `R₀` and
(14) (Section 3), after P. van den Driessche and J. Watmough, Math. Biosci. 180 (2002) 29–48; and
Remark 1, that `R₀` does not depend on the behavioural parameters. The source states `Ω` as
positively invariant and absorbing, and its proof bounds `lim sup N` and `lim inf N`; item 4 is
this attraction. Item 5 reads the source's disease-free equilibrium as the only equilibrium with
`C = I = 0`. -/
theorem reproduction_number (p : Parameters) (hp : p.IsAdmissible) :
    ∫ s in Ioi (0 : ℝ), p.a * Real.exp (-(p.a * s)) = 1 ∧
    ∫ s in Ioi (0 : ℝ), s * (p.a * Real.exp (-(p.a * s))) = 1 / p.a ∧
    (∀ I : ℝ → ℝ, Continuous I → (∃ B, ∀ τ, |I τ| ≤ B) → ∀ t,
      HasDerivAt (informationIndex p.a p.k I)
        (p.a * (p.k * I t - informationIndex p.a p.k I t)) t) ∧
    (∀ (x : ℝ → Fin 6 → ℝ) (T : ℝ), (∀ t ∈ Icc 0 T, HasDerivAt x (field p (x t)) t) →
      x 0 ∈ feasibleRegion p → ∀ t ∈ Icc 0 T, x t ∈ feasibleRegion p) ∧
    (∀ x : ℝ → Fin 6 → ℝ, (∀ t, 0 ≤ t → HasDerivAt x (field p (x t)) t) →
      (∀ i, 0 ≤ x 0 i) → 0 < totalPopulation (x 0) → ∀ η, 0 < η → ∀ᶠ t in atTop,
        (∀ i, 0 ≤ x t i) ∧ x t 5 ≤ p.k * (p.Λ / p.μ) + η ∧
        p.Λ / p.μ * (p.μ / (p.μ + p.d)) - η ≤ totalPopulation (x t) ∧
        totalPopulation (x t) ≤ p.Λ / p.μ + η) ∧
    (∀ y : Fin 6 → ℝ, (field p y = 0 ∧ y 2 = 0 ∧ y 3 = 0) ↔ y = dfe p) ∧
    (∀ y : Fin 6 → ℝ, field p y 2 = newInfections p y 0 - transfers p y 0 ∧
      field p y 3 = newInfections p y 1 - transfers p y 1) ∧
    HasFDerivAt (fun z : Fin 2 → ℝ => newInfections p (dfe p + ![0, 0, z 0, z 1, 0, 0]))
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (newInfectionMatrix p))) 0 ∧
    HasFDerivAt (fun z : Fin 2 → ℝ => transfers p (dfe p + ![0, 0, z 0, z 1, 0, 0]))
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (transferMatrix p))) 0 ∧
    (∀ i j, 0 ≤ newInfectionMatrix p i j) ∧ (transferMatrix p).IsNonsingularMMatrix ∧
    NextGenerationMatrix.R0 (newInfectionMatrix p) (transferMatrix p) = R0 p := by
  have hε : 0 ≤ p.ε := zero_le_one.trans hp.one_le_ε
  have hμν : 0 < p.μ + p.ν₀ := add_pos hp.μ_pos hp.ν₀_pos
  have h₁ : 0 < p.σ + p.δ + p.μ := by linarith [hp.σ_pos, hp.δ_pos, hp.μ_pos]
  have h₂ : 0 < p.ρ + p.μ + p.d := by linarith [hp.ρ_pos, hp.μ_pos, hp.d_pos]
  have hφμ : p.φ + p.μ ≠ 0 := by linarith [hp.φ_pos, hp.μ_pos]
  exact ⟨integral_memoryKernel hp.a_pos, integral_mul_memoryKernel hp.a_pos,
    fun I hI ⟨B, hB⟩ t => hasDerivAt_informationIndex hp.a_pos hI hB t,
    fun x T hx h0 => mapsTo_feasibleRegion hp hx h0,
    fun x hx h0 hN0 η hη => eventually_near_feasibleRegion hp hx h0 hN0 hη,
    eq_dfe_iff hp.μ_pos.ne' hμν.ne' hφμ hp.a_pos.ne', field_infected p,
    hasFDerivAt_newInfections hp.Λ_pos.ne' hp.μ_pos.ne' hμν.ne', hasFDerivAt_transfers p,
    newInfectionMatrix_nonneg hp.β_pos.le hε hp.μ_pos.le hμν,
    transferMatrix_isNonsingularMMatrix hp.σ_pos.le h₁ h₂,
    R0_eq hp.β_pos.le hε hp.μ_pos.le hp.σ_pos.le hμν h₁ h₂⟩

end Domains.Biology.Epidemiology.CarrierInformationVaccination
