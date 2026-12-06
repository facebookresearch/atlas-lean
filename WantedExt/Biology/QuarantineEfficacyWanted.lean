/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.Semigroup
public import MathlibExt.Probability.Process.PoissonProcess
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Probability.ConditionalProbability

/-!
# Quarantine efficacy as a phase-type escape probability
-/

@[expose] public section

namespace WantedExt.Biology.QuarantineEfficacyWanted

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open scoped NNReal

/-- The column generator on the ordered states
`(L₁, L₂, D₁, D₂, U₁, U₂, Rᴰ, Rᵁ, M)`, indexed from zero.
Entry `T i j` is the rate from `j` to `i`. The transitions are `L₁ → L₂` at rate `ε₁`,
`L₂ → D₁` at `p ε₂` and `L₂ → U₁` at `(1 - p) ε₂`, `D₁ → D₂` and `U₁ → U₂` at `γ`, `D₂ → Rᴰ` at
`(1 - δ) γ` and `D₂ → M` at `δ γ`, and `U₂ → Rᵁ` at `γ`. Each diagonal entry of a transient
state is minus its total outflow, and the columns of the absorbing states `Rᴰ, Rᵁ, M` are zero.
Arino et al. (2021) use this matrix for `ε₁, ε₂, γ > 0` and `p, δ ∈ [0, 1]`.
Source: Arino et al. (2021), Appendix A.1 and Appendix B.2. -/
def stageGenerator (ε₁ ε₂ γ p δ : ℝ) : Matrix (Fin 9) (Fin 9) ℝ :=
  fun i j => match i.val, j.val with
    | 0, 0 => -ε₁
    | 1, 0 => ε₁
    | 1, 1 => -ε₂
    | 2, 1 => p * ε₂
    | 4, 1 => (1 - p) * ε₂
    | 2, 2 => -γ
    | 3, 2 => γ
    | 3, 3 => -γ
    | 6, 3 => (1 - δ) * γ
    | 8, 3 => δ * γ
    | 4, 4 => -γ
    | 5, 4 => γ
    | 5, 5 => -γ
    | 7, 5 => γ
    | _, _ => 0

/-- The unobserved infected states `L₁, L₂, U₁, U₂`: the indices `0, 1, 4, 5` of the order
`(L₁, L₂, D₁, D₂, U₁, U₂, Rᴰ, Rᵁ, M)`. -/
def unobserved : Finset (Fin 9) := {0, 1, 4, 5}

/-- Evolution of an initial column distribution by `exp(t T)`.
The existing CTMC API uses row generators, so this is computed as
`C₀ ᵥ* ctmcTransition Tᵀ t`; `Matrix.exp_transpose` and `Matrix.vecMul_transpose`
identify it with `exp(t T) *ᵥ C₀`. -/
noncomputable def stateDistribution (T : Matrix (Fin 9) (Fin 9) ℝ)
    (C₀ : Fin 9 → ℝ) (t : ℝ) : Fin 9 → ℝ :=
  C₀ ᵥ* ctmcTransition Tᵀ t

/-- The efficacy `1 - u exp(t T) C₀`, with `u` indicating the unobserved infected states.
Its probability interpretation requires a normalized nonnegative initial distribution
and a valid column generator at nonnegative time. -/
noncomputable def quarantineEfficacy (T : Matrix (Fin 9) (Fin 9) ℝ)
    (C₀ : Fin 9 → ℝ) (t : ℝ) : ℝ :=
  1 - ∑ j ∈ unobserved, stateDistribution T C₀ t j

/-- The generator `stageGenerator` restricted to the six infected states
`(L₁, L₂, D₁, D₂, U₁, U₂)`, indexed from zero in the same order. Arino et al. (2021) use it for
`ε₁, ε₂, γ > 0` and `p, δ ∈ [0, 1]`.
Source: Arino et al. (2021), Appendix A.1 and Appendix B.2. -/
def infectedRestriction (ε₁ ε₂ γ p δ : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  fun i j => stageGenerator ε₁ ε₂ γ p δ (Fin.castLE (by decide) i) (Fin.castLE (by decide) j)

/-- `V`, the transition-rate matrix of the six infected states: the negation of
`infectedRestriction`. Arino et al. (2021) use it for `ε₁, ε₂, γ > 0` and `p ∈ [0, 1]`.
Source: Arino et al. (2021), Eq. (1) and Appendix B. -/
def nextGenV (ε₁ ε₂ γ p δ : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  -infectedRestriction ε₁ ε₂ γ p δ

/-- The infectiousness weights `b = (0, η, ξ, ξ, 1, 1)` on the six infected states:
`L₁` is non-infectious, `L₂` has relative infectiousness `η`, detected cases have
relative infectiousness `ξ`, and undetected cases have relative infectiousness `1`.
Arino et al. (2021) take `η, ξ ∈ [0, 1]`.
Source: Arino et al. (2021), Eq. (1). -/
def infectionWeights (η ξ : ℝ) : Fin 6 → ℝ := ![0, η, ξ, ξ, 1, 1]

/-- The initial infected distribution `Π = e_{L₁}`: a new infection starts in `L₁`.
Source: Arino et al. (2021), Eq. (1). -/
def initialInfected : Fin 6 → ℝ := ![1, 0, 0, 0, 0, 0]

/-- **Quarantine efficacy and independent Poisson releases.** The single-variant
reproduction number is the next-generation product `β * (b ᵥ* V⁻¹ ⬝ᵥ Π) * S₀`,
which equals `β * (η/ε₂ + 2pξ/γ + 2(1-p)/γ) * S₀` (Eq. (1)).
With positive progression rates `ε₁, ε₂, γ`, detection and fatality probabilities
`p, δ ∈ [0,1]`, and a normalized nonnegative initial distribution supported on
unobserved infection, efficacy lies in `[0,1]`, is nondecreasing, starts at zero,
and tends to one. Positive progression rates are required for eventual escape;
zero rates can trap an unobserved infection.

For each quarantine duration, `Z i` is traveller `i`'s state at release, with the CTMC
marginal law. These measurable marks are independent of one another and of the entire
Poisson arrival path. Keeping exactly the unobserved marks gives a Poisson process of
rate `(1-c(tq)) λ`. Time in this process is measured from the first possible release:
the count at time `s` counts releases by calendar time `tq + s` for arrivals starting
at zero. Thus the fixed quarantine delay translates the thinned arrival process.
Conditional on retained mass being positive, each retained mark has the normalized
restriction of `exp(tq T) C₀` to the unobserved states. No conditional law is asserted
when retained mass is zero. Rates and quarantine durations use `ℝ≥0`.

Source: J. Arino, P.-Y. Boëlle, E. Milliken and S. Portet,
"Risk of COVID-19 variant importation – How useful are travel control measures?",
Infectious Disease Modelling 6 (2021), 875,
https://doi.org/10.1016/j.idm.2021.06.006, Eq. (1), Appendix A.1,
Appendix B.2 (Eqs. (B.3)–(B.6)), and Sections 3.4–3.5. -/
theorem_wanted quarantine_efficacy_poisson_releases
    (ε₁ ε₂ γ p δ : ℝ) (β η ξ S₀ : ℝ) (C₀ : Fin 9 → ℝ)
    (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hγ : 0 < γ)
    (hp : p ∈ Set.Icc 0 1) (hδ : δ ∈ Set.Icc 0 1)
    (hC₀_nonneg : ∀ j, 0 ≤ C₀ j) (hC₀_sum : ∑ j, C₀ j = 1)
    (hC₀_support : ∀ j, j ∉ unobserved → C₀ j = 0) :
    let T := stageGenerator ε₁ ε₂ γ p δ
    let c := quarantineEfficacy T C₀
    (β * (((infectionWeights η ξ) ᵥ* (nextGenV ε₁ ε₂ γ p δ)⁻¹) ⬝ᵥ initialInfected) * S₀
      = β * (η / ε₂ + 2 * p * ξ / γ + 2 * (1 - p) / γ) * S₀) ∧
    (∀ t : ℝ≥0, c t ∈ Set.Icc 0 1) ∧
    Monotone (fun t : ℝ≥0 => c t) ∧
    c 0 = 0 ∧
    Tendsto (fun t : ℝ≥0 => c t) atTop (𝓝 1) ∧
    (∀ tq : ℝ≥0, ∀ {Ω : Type*} [MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P] (lam : ℝ≥0)
      (N : ℝ≥0 → Ω → ℕ) (Z : ℕ → Ω → Fin 9)
      (hN : IsPoissonProcess N lam P)
      (hZ_measurable : ∀ i, Measurable (Z i))
      (hZ_independent : iIndepFun Z P)
      (hNZ : IndepFun (fun ω t => N t ω) (fun ω i => Z i ω) P)
      (hZ_law : ∀ i j, P.real {ω | Z i ω = j} = stateDistribution T C₀ tq j),
      IsPoissonProcess
        (PoissonProcess.thinning N (fun i ω => decide (Z i ω ∈ unobserved)))
        (Real.toNNReal (1 - c tq) * lam) P ∧
      ((Real.toNNReal (1 - c tq) * lam : ℝ≥0) : ℝ) = (1 - c tq) * lam ∧
      (∀ i, P.real {ω | Z i ω ∈ unobserved} = 1 - c tq) ∧
      (0 < 1 - c tq → ∀ i j,
        (ProbabilityTheory.cond P {ω | Z i ω ∈ unobserved}).real {ω | Z i ω = j} =
          if j ∈ unobserved then stateDistribution T C₀ tq j / (1 - c tq) else 0))

end WantedExt.Biology.QuarantineEfficacyWanted
