/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.PerturbedBestResponse
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Fin.Basic
public import Domains.Biology.Epidemiology.SEIRGlobalStability
import Mathlib.Analysis.Calculus.Deriv.Mul
import MathlibExt.Analysis.ODE.BarrierDissipation
import MathlibExt.Analysis.SpecialFunctions.Log.Inequalities
import MathlibExt.Analysis.Calculus.DotProductGradient
import Domains.Biology.Epidemiology.SISVaccination
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.IntermediateValue

/-!
# The SIRS epidemic population game under perturbed best responses: model and convergence

The closed loop of Park, Certório, Martins and La couples a normalized SIRS epidemic model
`İ = (𝓑 (1 - I - R) - σ) I`, `Ṙ = γ I - ω R` to a population of agents choosing among `n`
strategies with transmission rates `β⃗ᵢ`. The mean transmission rate is `𝓑 = β⃗ ⬝ᵥ x`, where the
population state `x` follows the perturbed best response dynamics `ẋ = C(r - c(I)) - x` for the
choice function `C` of a perturbation `Q` (`MathlibExt.GameTheory.PerturbedBestResponse`). A
planner sets the rewards `r = q β⃗ + r̄ + c̃(I) - c̃(Ī)` through the state
`q̇ = κ ((Î - I) + η (log I - log Î) + υ² (β̄ - 𝓑) + (𝓑 / γ) (R - R̂) (1 - η - R))`.

## Main definitions

* `Parameters`: the rates, the constants of the payoff mechanism and the costs, with the derived
  quantities `Parameters.σ`, `Parameters.ω`, `Parameters.η`, `Parameters.Ibar`,
  `Parameters.Ihat`, `Parameters.Rhat`, `Parameters.ctilde`, `Parameters.reward`,
  `Parameters.plannerRate` and `Parameters.payoffBase`.
* `IsSolution`: a solution of the closed loop on `[0, ∞)`.

## Implementation notes

`tendsto_of_isSolution` is the convergence statement, item 1 of
`Domains.Biology.Epidemiology.EpidemicPopulationGamePBR.convergence_and_local_rate`. Its proof
follows the source's Lyapunov function, the δ-storage function of the population dynamics over
`κ` plus the storage function of the epidemic part in the variables `𝓑 I`, `𝓑 R` and `𝓑`; under
the hypotheses of item 1 it is nonincreasing along solutions at positive times. The source's
Appendix B, Part 2 argument, in the abstract form `tendsto_zero_of_dissipation`, then gives
`I - Î → 0`, `R - R̂ → 0` and the convergence of the δ-storage to `0`, and barrier arguments
(`eventually_le_of_deriv_le`) bound `q` and give `q → q̄`. LaSalle's invariance principle is
not used, and neither does the source's proof (Appendix B) use it.

## References

* S. Park, J. Certório, N. C. Martins and R. J. La, *Epidemic population games and perturbed best
  response dynamics*, IEEE Transactions on Automatic Control 70 (2025), 6036–6049;
  arXiv:2401.15475 (version 3), Sections I and III, Theorem 1 and Appendix B.
-/

@[expose] public section

open Set Filter Real
open scoped Topology

namespace Domains.Biology.Epidemiology.EpidemicPopulationGamePBR

open MathlibExt.GameTheory.PerturbedBestResponse
open MathlibExt.Biology.Epidemiology.SEIRVital
open MathlibExt.Analysis.ODE.BarrierDissipation

variable {n : ℕ}

/-- **Parameters of the SIRS epidemic population game with a dynamic payoff mechanism.** For `n`
strategies, indexed by `Fin n` (the last index `⊤` is the source's `n`-th strategy): the
transmission rates `β⃗ᵢ` of the strategies; the recovery rate `γ`, the rate `ψ` at which
recovered individuals become susceptible and the birth rate `θ` of the normalized SIRS model;
the time scale `κ` of the planner's state and the constant `υ` of its dynamics; the endemic
transmission rate `β̄` and the stationary reward vector `r̄` chosen by the planner; and the
inherent costs `c(I) = (c₁(I), …, cₙ(I))` of the strategies as functions of the infectious
fraction `I`. No signs, orderings or continuity are imposed.

Source: S. Park, J. Certório, N. C. Martins and R. J. La, *Epidemic population games and perturbed
best response dynamics*, IEEE Trans. Automat. Control 70 (2025); arXiv:2401.15475, Sections I-A
and I-C (the transmission rates `β⃗` and the costs `c`), Section I-B (the rates `γ`, `ψ`, `θ` of
the model (EPGa,b)) and Section III (the constants `κ`, `υ`, `β̄` and `r̄` of the payoff
mechanism (12a)–(12b)). -/
structure Parameters (n : ℕ) where
  /-- The transmission rates `β⃗ᵢ` of the strategies. -/
  β : Fin n → ℝ
  /-- The recovery rate `γ`. -/
  γ : ℝ
  /-- The waning-immunity rate `ψ`. -/
  ψ : ℝ
  /-- The birth rate `θ`. -/
  θ : ℝ
  /-- The time scale `κ` of the planner's state. -/
  κ : ℝ
  /-- The weight `υ` of the transmission-rate error in the planner's dynamics. -/
  υ : ℝ
  /-- The target endemic transmission rate `β̄`. -/
  βbar : ℝ
  /-- The stationary reward vector `r̄`. -/
  rbar : Fin n → ℝ
  /-- The strategy costs `c(I)` as functions of the infectious fraction `I`. -/
  c : ℝ → Fin n → ℝ

namespace Parameters

variable (P : Parameters n)

/-- **Removal rate of the SIRS model.** For parameters `P`, `σ = γ + θ`, the sum of the recovery
rate `γ` and the birth rate `θ`.

Source: S. Park, J. Certório, N. C. Martins and R. J. La, *Epidemic population games and perturbed
best response dynamics*, IEEE Trans. Automat. Control 70 (2025); arXiv:2401.15475, Section I-B
(`σ := γ + θ` in the model (EPGa,b)). -/
def σ : ℝ := P.γ + P.θ

/-- **Rate of return to susceptibility in the SIRS model.** For parameters `P`, `ω = ψ + θ`, the
sum of the rate `ψ` of waning immunity and the birth rate `θ`.

Source: S. Park, J. Certório, N. C. Martins and R. J. La, *Epidemic population games and perturbed
best response dynamics*, IEEE Trans. Automat. Control 70 (2025); arXiv:2401.15475, Section I-B
(`ω := ψ + θ` in the model (EPGa,b)). -/
def ω : ℝ := P.ψ + P.θ

/-- **The constant `η` of the payoff mechanism.** For parameters `P`, `η = ω / (ω + γ)`, with
Lean's convention `x / 0 = 0`.

Source: S. Park, J. Certório, N. C. Martins and R. J. La, *Epidemic population games and perturbed
best response dynamics*, IEEE Trans. Automat. Control 70 (2025); arXiv:2401.15475, Section III,
after (12a)–(12b) (`η = ω / (ω + γ)`). -/
noncomputable def η : ℝ := P.ω / (P.ω + P.γ)

/-- **Target endemic infectious fraction.** For parameters `P`, `Ī = η (1 - σ / β̄)`, with Lean's
convention `x / 0 = 0`.

Source: S. Park, J. Certório, N. C. Martins and R. J. La, *Epidemic population games and perturbed
best response dynamics*, IEEE Trans. Automat. Control 70 (2025); arXiv:2401.15475, Section III,
after (12a)–(12b) (`Ī = η (1 - σ / β̄)`). -/
noncomputable def Ibar : ℝ := P.η * (1 - P.σ / P.βbar)

/-- **Reference endemic infectious fraction.** For parameters `P` and a transmission rate `𝓑`,
`Î(𝓑) = η (1 - σ / 𝓑)`, with Lean's convention `x / 0 = 0`.

Source: S. Park, J. Certório, N. C. Martins and R. J. La, *Epidemic population games and perturbed
best response dynamics*, IEEE Trans. Automat. Control 70 (2025); arXiv:2401.15475, Section III,
after (12a)–(12b) (`Î = η (1 - σ / 𝓑)`). -/
noncomputable def Ihat (B : ℝ) : ℝ := P.η * (1 - P.σ / B)

/-- **Reference endemic recovered fraction.** For parameters `P` and a transmission rate `𝓑`,
`R̂(𝓑) = (1 - η) (1 - σ / 𝓑)`, with Lean's convention `x / 0 = 0`.

Source: S. Park, J. Certório, N. C. Martins and R. J. La, *Epidemic population games and perturbed
best response dynamics*, IEEE Trans. Automat. Control 70 (2025); arXiv:2401.15475, Section III,
after (12a)–(12b) (`R̂ = (1 - η) (1 - σ / 𝓑)`). -/
noncomputable def Rhat (B : ℝ) : ℝ := (1 - P.η) * (1 - P.σ / B)

/-- **Cost differentials.** For parameters `P` with at least one strategy and an infectious
fraction `I`, `c̃ᵢ(I) = cᵢ(I) - cₙ(I)`, with `n` the last strategy `⊤`.

Source: S. Park, J. Certório, N. C. Martins and R. J. La, *Epidemic population games and perturbed
best response dynamics*, IEEE Trans. Automat. Control 70 (2025); arXiv:2401.15475, Section I-C, (8).
-/
def ctilde [NeZero n] (I : ℝ) : Fin n → ℝ := fun i => P.c I i - P.c I ⊤

/-- **Reward of the payoff mechanism.** For parameters `P` with at least one strategy, an
infectious fraction `I` and a planner state `q`, the reward `r = q β⃗ + r̄ + c̃(I) - c̃(Ī)`.

Source: S. Park, J. Certório, N. C. Martins and R. J. La, *Epidemic population games and perturbed
best response dynamics*, IEEE Trans. Automat. Control 70 (2025); arXiv:2401.15475, Section III,
(12b). -/
noncomputable def reward [NeZero n] (I q : ℝ) : Fin n → ℝ :=
  q • P.β + P.rbar + P.ctilde I - P.ctilde P.Ibar

/-- **Rate of the planner's state.** For parameters `P`, fractions `I`, `R` and a transmission rate
`𝓑`, `G = κ ((Î - I) + η (log I - log Î) + υ² (β̄ - 𝓑) + (𝓑 / γ) (R - R̂) (1 - η - R))`, with
`Î = Î(𝓑)` and `R̂ = R̂(𝓑)`. The logarithm is `Real.log` (`log 0 = 0` and `log (-a) = log a`), and
the division `𝓑 / γ` follows Lean's convention `x / 0 = 0`.

Source: S. Park, J. Certório, N. C. Martins and R. J. La, *Epidemic population games and perturbed
best response dynamics*, IEEE Trans. Automat. Control 70 (2025); arXiv:2401.15475, Section III,
(12a). -/
noncomputable def plannerRate (I R B : ℝ) : ℝ :=
  P.κ * ((P.Ihat B - I) + P.η * (Real.log I - Real.log (P.Ihat B)) + P.υ ^ 2 * (P.βbar - B) +
    B / P.γ * (R - P.Rhat B) * (1 - P.η - R))

end Parameters

/-- **Solution of the closed loop of the SIRS epidemic population game.** For parameters `P` and a
perturbation `Q`, functions `I R q : ℝ → ℝ` and `x : ℝ → Fin n → ℝ` solve the closed loop on
`[0, ∞)` when at every `t ≥ 0`, with derivatives within `[0, ∞)`,
`İ = (𝓑 (1 - I - R) - σ) I`, `Ṙ = γ I - ω R`,
`q̇ = κ ((Î - I) + η (log I - log Î) + υ² (β̄ - 𝓑) + (𝓑 / γ) (R - R̂) (1 - η - R))` and
`ẋ = C(r - c(I)) - x`, where `𝓑 = β⃗ ⬝ᵥ x`, `σ = γ + θ`, `ω = ψ + θ`, `η = ω / (ω + γ)`,
`Î = η (1 - σ / 𝓑)`, `R̂ = (1 - η) (1 - σ / 𝓑)`, `C = choice Q`, `r = q β⃗ + r̄ + c̃(I) - c̃(Ī)`,
`c̃ᵢ = cᵢ - cₙ` and `Ī = η (1 - σ / β̄)`. The logarithm is `Real.log` (`log 0 = 0` and
`log (-a) = log a`), and division by `0` gives `0`.

Source: S. Park, J. Certório, N. C. Martins and R. J. La, *Epidemic population games and perturbed
best response dynamics*, IEEE Trans. Automat. Control 70 (2025); arXiv:2401.15475, Section I-B
(the model (EPGa)–(EPGd) and the dynamics (PBR EDM)), Sections I-A and I-C (the payoff
`p = r - c(I)` of (1) and the differentials `c̃` of (8)) and Section III (the functions `G` and
`H` of the payoff mechanism, (12a)–(12b)). -/
structure IsSolution [NeZero n] (P : Parameters n) (Q : (Fin n → ℝ) → ℝ) (I R q : ℝ → ℝ)
    (x : ℝ → Fin n → ℝ) : Prop where
  /-- `İ = (𝓑 (1 - I - R) - σ) I` with `𝓑 = β⃗ ⬝ᵥ x`. -/
  infected : ∀ t, 0 ≤ t →
    HasDerivWithinAt I ((P.β ⬝ᵥ x t * (1 - I t - R t) - P.σ) * I t) (Ici 0) t
  /-- `Ṙ = γ I - ω R`. -/
  recovered : ∀ t, 0 ≤ t → HasDerivWithinAt R (P.γ * I t - P.ω * R t) (Ici 0) t
  /-- `q̇ = G(I, R, 𝓑)`. -/
  planner : ∀ t, 0 ≤ t → HasDerivWithinAt q (P.plannerRate (I t) (R t) (P.β ⬝ᵥ x t)) (Ici 0) t
  /-- `ẋ = C(p) - x` with payoff `p = r - c(I)`. -/
  population : ∀ t, 0 ≤ t →
    HasDerivWithinAt x (choice Q (P.reward (I t) (q t) - P.c (I t)) - x t) (Ici 0) t

namespace Parameters

variable (P : Parameters n)

/-- **Constant part of the payoff.** For parameters `P` with at least one strategy, the vector
`p₀ = r̄ - c̃(Ī)`.

Source: S. Park, J. Certório, N. C. Martins and R. J. La, *Epidemic population games and perturbed
best response dynamics*, IEEE Trans. Automat. Control 70 (2025); arXiv:2401.15475, Appendix B, Lemma
2 (the choice `C(q β⃗ + r̄ - c̃(Ī))`). -/
noncomputable def payoffBase [NeZero n] : Fin n → ℝ := P.rbar - P.ctilde P.Ibar

/-- **Storage function of the epidemic part.** For parameters `P` and reals `I`, `R` and `𝓑`, the
value `𝒮(I, R, 𝓑) = g(𝓘̂, 𝓘) + (𝓡 - 𝓡̂)² / (2 γ) + υ² (𝓑 - β̄)² / 2` in the scaled variables
`𝓘 = 𝓑 I` and `𝓡 = 𝓑 R`, where `𝓘̂ = η (𝓑 - σ)`, `𝓡̂ = (1 - η) (𝓑 - σ)` and
`g(a, u) = u - a - a log (u / a)` is the Volterra function `volterra`. The logarithm is `Real.log`
(`log 0 = 0` and `log (-a) = log a`), and division by `0` gives `0`.

Source: S. Park, J. Certório, N. C. Martins and R. J. La, *Epidemic population games and perturbed
best response dynamics*, IEEE Trans. Automat. Control 70 (2025); arXiv:2401.15475, Appendix B, (27).
-/
noncomputable def epgStorage (I R B : ℝ) : ℝ :=
  volterra (P.η * (B - P.σ)) (B * I) + 1 / (2 * P.γ) * (B * R - (1 - P.η) * (B - P.σ)) ^ 2 +
    P.υ ^ 2 / 2 * (B - P.βbar) ^ 2

end Parameters

variable {P : Parameters n}

/-- **The payoff of the closed loop and `q β⃗ + p₀` have the same choice.** For parameters `P` with
at least one strategy, an admissible perturbation `Q` with choice `C = choice Q`, an infectious
fraction `I` and a planner state `q`, `C(r - c(I)) = C(q β⃗ + p₀)`, where
`r = q β⃗ + r̄ + c̃(I) - c̃(Ī)` and `p₀ = r̄ - c̃(Ī)`: the two payoffs differ by `-cₙ(I)` in every
entry.

Source: S. Park, J. Certório, N. C. Martins and R. J. La, *Epidemic population games and perturbed
best response dynamics*, IEEE Trans. Automat. Control 70 (2025); arXiv:2401.15475, Section III,
after (13) (adding an equal value to each entry of the payoff vector does not affect the results),
and Appendix B, which writes the choice as `C(q β⃗ + r̄ - c̃(Ī))`. -/
theorem choice_payoff [NeZero n] {Q : (Fin n → ℝ) → ℝ} (hQ : IsAdmissiblePerturbation Q)
    (I q : ℝ) : choice Q (P.reward I q - P.c I) = choice Q (q • P.β + P.payoffBase) := by
  have h : P.reward I q - P.c I = fun i => (q • P.β + P.payoffBase) i + -P.c I ⊤ := by
    ext i
    simp only [Parameters.reward, Parameters.payoffBase, Parameters.ctilde, Pi.add_apply,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [h, choice_add_const hQ]

/-- **Derivative of the epidemic storage function along the closed loop.** Let the parameters `P`
satisfy `γ > 0`, `ω > 0` and `κ ≠ 0`, and let `I`, `R`, `𝓑 : ℝ → ℝ`, a set `s` and a time `t` with
`I(t) > 0`, `𝓑(t) > 0` and `σ < 𝓑(t)` be such that, within `s` at `t`,
`İ = (𝓑 (1 - I - R) - σ) I`, `Ṙ = γ I - ω R` and `𝓑` has derivative `Ḃ`. Then
`τ ↦ 𝒮(I(τ), R(τ), 𝓑(τ))` (`Parameters.epgStorage`) has derivative
`-(𝓑 I - η (𝓑 - σ))² - (ω / γ) (𝓑 R - (1 - η) (𝓑 - σ))² - (G(I, R, 𝓑) / κ) Ḃ` within `s` at `t`,
where `G` is the planner's rate `Parameters.plannerRate`.

Source: S. Park, J. Certório, N. C. Martins and R. J. La, *Epidemic population games and perturbed
best response dynamics*, IEEE Trans. Automat. Control 70 (2025); arXiv:2401.15475, Appendix B, the
epidemic part of the relation (28). The identity for the epidemic part alone is not stated in the
cited source. -/
theorem hasDerivWithinAt_epgStorage {I R B : ℝ → ℝ} {Bdot : ℝ} {s : Set ℝ} {t : ℝ}
    (hI : HasDerivWithinAt I ((B t * (1 - I t - R t) - P.σ) * I t) s t)
    (hR : HasDerivWithinAt R (P.γ * I t - P.ω * R t) s t) (hB : HasDerivWithinAt B Bdot s t)
    (hIt : 0 < I t) (hBt : 0 < B t) (hBσ : P.σ < B t) (hγ : 0 < P.γ) (hω : 0 < P.ω)
    (hκ : P.κ ≠ 0) :
    HasDerivWithinAt (fun τ => P.epgStorage (I τ) (R τ) (B τ))
      (-(B t * I t - P.η * (B t - P.σ)) ^ 2 -
        P.ω / P.γ * (B t * R t - (1 - P.η) * (B t - P.σ)) ^ 2 -
        P.plannerRate (I t) (R t) (B t) / P.κ * Bdot) s t := by
  have hη0 : 0 < P.η := div_pos hω (by linarith)
  have hBσ' : 0 < B t - P.σ := by linarith
  have ha0 : 0 < P.η * (B t - P.σ) := mul_pos hη0 hBσ'
  have hu0 : 0 < B t * I t := mul_pos hBt hIt
  have hu := hB.mul hI
  have ha := (hB.sub_const P.σ).const_mul P.η
  have hlogd := (hu.div ha ha0.ne').log (div_pos hu0 ha0).ne'
  have hvol := (hu.sub ha).sub (ha.mul hlogd)
  have hv := (hB.mul hR).sub ((hB.sub_const P.σ).const_mul (1 - P.η))
  have hsq := (hv.pow 2).const_mul (1 / (2 * P.γ))
  have hw := ((hB.sub_const P.βbar).pow 2).const_mul (P.υ ^ 2 / 2)
  have htot := (hvol.add hsq).add hw
  unfold Parameters.epgStorage volterra
  refine htot.congr_deriv ?_
  have hIhat : P.Ihat (B t) = P.η * (B t - P.σ) / B t := by
    simp only [Parameters.Ihat]; field_simp
  have hRhat : P.Rhat (B t) = (1 - P.η) * (B t - P.σ) / B t := by
    simp only [Parameters.Rhat]; field_simp
  have hlog : Real.log (B t * I t / (P.η * (B t - P.σ))) = Real.log (I t) - Real.log (P.Ihat (B t))
      := by
    rw [hIhat, Real.log_div hu0.ne' ha0.ne', Real.log_div ha0.ne' hBt.ne',
      Real.log_mul hBt.ne' hIt.ne']
    ring
  simp only [Parameters.plannerRate, Pi.mul_apply, Pi.div_apply, Pi.sub_apply]
  rw [hlog, hIhat, hRhat]
  have hωγ : P.ω + P.γ ≠ 0 := by linarith
  have hBσ0 : B t - P.σ ≠ 0 := hBσ'.ne'
  simp only [Parameters.η] at ha0 ⊢
  norm_num
  field_simp
  ring

/-- **The equilibrium planner state exists.** For parameters `P` with at least one strategy, an
admissible perturbation `Q` with choice `C = choice Q`, and `β⃗ᵢ < β̄ < β⃗ⱼ` for some strategies
`i` and `j`, the map `q ↦ β⃗ ⬝ᵥ C(q β⃗ + p₀)` is strictly increasing and takes the value `β̄` at
some `q̄`, where `p₀ = r̄ - c̃(Ī)`.

Source: S. Park, J. Certório, N. C. Martins and R. J. La, *Epidemic population games and perturbed
best response dynamics*, IEEE Trans. Automat. Control 70 (2025); arXiv:2401.15475, Appendix B, Lemma
2 (the map is increasing) and Part 3 (by Lemma 2 there is `q̄` with
`β̄ = β⃗' C(q̄ β⃗ + r̄ - c̃(Ī))`), stated there for `β⃗₁ < ⋯ < β⃗ₙ` and `β̄ ∈ (σ, β⃗ₙ)`. The
condition `β⃗ᵢ < β̄` for some `i`, without which `q̄` need not exist, is not stated in the cited
source. -/
theorem exists_qbar_of [NeZero n] {Q : (Fin n → ℝ) → ℝ} (hQ : IsAdmissiblePerturbation Q)
    (hlo : ∃ i, P.β i < P.βbar) (hhi : ∃ j, P.βbar < P.β j) :
    StrictMono (fun q' : ℝ => P.β ⬝ᵥ choice Q (q' • P.β + P.payoffBase)) ∧
      ∃ qbar : ℝ, P.β ⬝ᵥ choice Q (qbar • P.β + P.payoffBase) = P.βbar := by
  obtain ⟨i, hi⟩ := hlo
  obtain ⟨j, hj⟩ := hhi
  have hmono := strictMono_dotProduct_choice hQ ⟨i, j, by linarith⟩ P.payoffBase
  refine ⟨hmono, ?_⟩
  set φ : ℝ → ℝ := fun q' => P.β ⬝ᵥ choice Q (q' • P.β + P.payoffBase) with hφ
  have hφc : Continuous φ :=
    continuous_const.dotProduct ((continuous_choice hQ).comp
      (show Continuous fun q' : ℝ => q' • P.β + P.payoffBase by fun_prop))
  obtain ⟨zp, hzp, hzpb⟩ := exists_mem_simplexInterior_lt_dotProduct P.β hj
  obtain ⟨zm, hzm, hzmb⟩ := exists_mem_simplexInterior_lt_dotProduct (-P.β) (j := i)
    (b := -P.βbar) (by simp only [Pi.neg_apply]; linarith)
  rw [neg_dotProduct] at hzmb
  obtain ⟨Kp, hKp, -⟩ := dotProduct_choice_bounds hQ P.β P.payoffBase hzp
  obtain ⟨Km, -, hKm⟩ := dotProduct_choice_bounds hQ P.β P.payoffBase hzm
  set dp := P.β ⬝ᵥ zp - P.βbar with hdp_def
  set dm := P.βbar - P.β ⬝ᵥ zm with hdm_def
  have hdp : 0 < dp := by simp only [dp]; linarith
  have hdm : 0 < dm := by simp only [dm]; linarith
  set qp : ℝ := 2 * |Kp| / dp + 1
  set qm : ℝ := -(2 * |Km| / dm + 1)
  have hqp : 0 < qp := by positivity
  have hqm : qm < 0 := by
    have : 0 ≤ 2 * |Km| / dm := by positivity
    simp only [qm]; linarith
  have hφp : P.βbar < φ qp := by
    have h1 := hKp qp hqp
    have h2 : Kp / qp < dp := by
      rw [div_lt_iff₀ hqp]
      have : dp * qp = 2 * |Kp| + dp := by simp only [qp]; field_simp
      rw [this]; linarith [le_abs_self Kp, abs_nonneg Kp]
    simp only [φ]; linarith
  have hφm : φ qm < P.βbar := by
    have h1 := hKm qm hqm
    have h2 : Km / |qm| < dm := by
      have habs : |qm| = 2 * |Km| / dm + 1 := by
        rw [abs_of_neg hqm]; simp only [qm]; ring
      rw [habs, div_lt_iff₀ (by positivity)]
      have : dm * (2 * |Km| / dm + 1) = 2 * |Km| + dm := by field_simp
      rw [this]; linarith [le_abs_self Km, abs_nonneg Km]
    simp only [φ]; linarith
  have hle : qm ≤ qp := by linarith
  obtain ⟨qbar, -, hq⟩ := intermediate_value_Icc hle hφc.continuousOn ⟨hφm.le, hφp.le⟩
  exact ⟨qbar, hq⟩

end Domains.Biology.Epidemiology.EpidemicPopulationGamePBR

end

/-! ### The proof of the convergence theorem (module-private) -/

open Set Filter Real
open scoped Topology

namespace Domains.Biology.Epidemiology.EpidemicPopulationGamePBR

open MathlibExt.GameTheory.PerturbedBestResponse
open MathlibExt.Biology.Epidemiology.SEIRVital
open MathlibExt.Analysis.ODE.BarrierDissipation

variable {n : ℕ} {P : Parameters n}

section Convergence

variable [NeZero n] {Q : (Fin n → ℝ) → ℝ} {I R q : ℝ → ℝ} {x : ℝ → Fin n → ℝ} {Bmin : ℝ}

-- The standing hypotheses of the convergence theorem.
structure Standing (P : Parameters n) (Q : (Fin n → ℝ) → ℝ) (I R q : ℝ → ℝ)
    (x : ℝ → Fin n → ℝ) (Bmin : ℝ) : Prop where
  hQ : IsAdmissiblePerturbation Q
  hβ : ∀ i, 0 < P.β i
  hγ : 0 < P.γ
  hω : 0 < P.ω
  hκ : 0 < P.κ
  hυ : 0 < P.υ
  hlo : ∃ i, P.β i < P.βbar
  hhi : ∃ j, P.βbar < P.β j
  hσB : P.σ < Bmin
  sol : IsSolution P Q I R q x
  hI0 : 0 < I 0
  hx0 : (∀ i, 0 ≤ x 0 i) ∧ ∑ i, x 0 i = 1
  hB : ∀ t, 0 ≤ t → Bmin ≤ P.β ⬝ᵥ x t

namespace Standing

variable (h : Standing P Q I R q x Bmin)
include h

private theorem hη : 0 < P.η := div_pos h.hω (by linarith [h.hω, h.hγ])

private theorem hη1 : P.η < 1 := by
  rw [Parameters.η, div_lt_one (by linarith [h.hω, h.hγ])]; linarith [h.hγ]

private theorem x_deriv {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt x (choice Q (q t • P.β + P.payoffBase) - x t) (Ici 0) t := by
  rw [← choice_payoff h.hQ]; exact h.sol.population t ht

private theorem continuousOn_I : ContinuousOn I (Ici 0) :=
  fun t ht => (h.sol.infected t ht).continuousWithinAt

private theorem continuousOn_R : ContinuousOn R (Ici 0) :=
  fun t ht => (h.sol.recovered t ht).continuousWithinAt

private theorem continuousOn_q : ContinuousOn q (Ici 0) :=
  fun t ht => (h.sol.planner t ht).continuousWithinAt

private theorem continuousOn_x : ContinuousOn x (Ici 0) :=
  fun t ht => (h.sol.population t ht).continuousWithinAt

private theorem continuousOn_B : ContinuousOn (fun t => P.β ⬝ᵥ x t) (Ici 0) :=
  fun _ ht => (Real.hasDerivWithinAt_dotProduct P.β (h.x_deriv ht)).continuousWithinAt

-- Under the standing hypotheses, the coordinates of `x t` sum to one for `t ≥ 0`.
private theorem sum_x {t : ℝ} (ht : 0 ≤ t) : ∑ i, x t i = 1 := by
  set f : ℝ → ℝ := fun τ => Real.exp τ * (∑ i, x τ i - 1) with hf
  have hderiv : ∀ τ ∈ Ico 0 t, HasDerivWithinAt f 0 (Ici τ) τ := by
    intro τ hτ
    have hx := (h.x_deriv hτ.1).mono (Ici_subset_Ici.2 hτ.1)
    have hs := Real.hasDerivWithinAt_dotProduct (fun _ => (1 : ℝ)) hx
    have := (Real.hasDerivAt_exp τ).hasDerivWithinAt.mul (hs.sub_const 1)
    convert this using 1
    · ext σ; simp [f, dotProduct]
    · have hy := (choice_spec h.hQ (q τ • P.β + P.payoffBase)).1.2
      simp only [dotProduct, one_mul, Finset.sum_sub_distrib, Pi.sub_apply] at hy ⊢
      rw [hy]; ring
  have hcont : ContinuousOn f (Icc 0 t) := by
    refine (Real.continuous_exp.continuousOn).mul ?_
    refine ContinuousOn.sub ?_ continuousOn_const
    exact continuousOn_finsetSum _ fun i _ =>
      ((continuous_apply i).comp_continuousOn (h.continuousOn_x.mono Icc_subset_Ici_self))
  have := constant_of_has_deriv_right_zero hcont hderiv t ⟨ht, le_rfl⟩
  simp only [f, h.hx0.2, sub_self, mul_zero] at this
  have he := Real.exp_pos t
  have : ∑ i, x t i - 1 = 0 := by
    rcases mul_eq_zero.1 this with h1 | h1
    · exact absurd h1 he.ne'
    · exact h1
  linarith

-- Under the standing hypotheses, the coordinates of `x t` are positive for `t > 0`.
private theorem x_pos {t : ℝ} (ht : 0 < t) (i : Fin n) : 0 < x t i := by
  set f : ℝ → ℝ := fun τ => Real.exp τ * x τ i with hf
  have hderiv : ∀ τ ∈ interior (Icc 0 t), HasDerivWithinAt f
      (Real.exp τ * choice Q (q τ • P.β + P.payoffBase) i) (interior (Icc 0 t)) τ := by
    intro τ hτ
    rw [interior_Icc] at hτ ⊢
    have hxa := (h.x_deriv hτ.1.le).hasDerivAt (Ici_mem_nhds hτ.1)
    have := (Real.hasDerivAt_exp τ).mul (hasDerivAt_pi.1 hxa i)
    refine this.hasDerivWithinAt.congr_deriv ?_
    simp only [Pi.sub_apply]; ring
  have hcont : ContinuousOn f (Icc 0 t) := by
    refine (Real.continuous_exp.continuousOn).mul ?_
    exact (continuous_apply i).comp_continuousOn (h.continuousOn_x.mono Icc_subset_Ici_self)
  have hmono := strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 t) hcont hderiv
    fun τ _ => mul_pos (Real.exp_pos τ) ((choice_spec h.hQ _).1.1 i)
  have := hmono ⟨le_rfl, ht.le⟩ ⟨ht.le, le_rfl⟩ ht
  simp only [f, Real.exp_zero, one_mul] at this
  have h0 := h.hx0.1 i
  by_contra hneg
  push Not at hneg
  have : Real.exp t * x t i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos t).le hneg
  linarith

private theorem x_nonneg {t : ℝ} (ht : 0 ≤ t) (i : Fin n) : 0 ≤ x t i := by
  rcases ht.eq_or_lt with h0 | h0
  · subst h0; exact h.hx0.1 i
  · exact (h.x_pos h0 i).le

private theorem x_mem {t : ℝ} (ht : 0 < t) : x t ∈ simplexInterior (Fin n) :=
  ⟨h.x_pos ht, h.sum_x ht.le⟩

private theorem x_le_one {t : ℝ} (ht : 0 ≤ t) (i : Fin n) : x t i ≤ 1 := by
  rw [← h.sum_x ht]
  exact Finset.single_le_sum (fun j _ => h.x_nonneg ht j) (Finset.mem_univ i)

-- Under the standing hypotheses, `0 < 𝓑 ≤ ∑ β⃗ᵢ` and `σ < 𝓑` for `t ≥ 0`.
private theorem B_pos {t : ℝ} (ht : 0 ≤ t) : 0 < P.β ⬝ᵥ x t := by
  obtain ⟨i, hi⟩ : ∃ i, 0 < x t i := by
    by_contra hcon
    push Not at hcon
    have : ∑ i, x t i ≤ 0 := Finset.sum_nonpos fun i _ => hcon i
    linarith [h.sum_x ht]
  exact Finset.sum_pos' (fun j _ => mul_nonneg (h.hβ j).le (h.x_nonneg ht j))
    ⟨i, Finset.mem_univ i, mul_pos (h.hβ i) hi⟩

private theorem B_le {t : ℝ} (ht : 0 ≤ t) : P.β ⬝ᵥ x t ≤ ∑ i, P.β i := by
  refine Finset.sum_le_sum fun i _ => ?_
  have := h.x_le_one ht i
  nlinarith [h.hβ i, h.x_nonneg ht i]

private theorem B_gt {t : ℝ} (ht : 0 ≤ t) : P.σ < P.β ⬝ᵥ x t := h.hσB.trans_le (h.hB t ht)

-- Under the standing hypotheses, `I t > 0` for `t ≥ 0`.
private theorem I_pos {t : ℝ} (ht : 0 ≤ t) : 0 < I t :=
  pos_of_hasDerivWithinAt_eq_mul (g := fun τ => P.β ⬝ᵥ x τ * (1 - I τ - R τ) - P.σ)
    ((h.continuousOn_B.mul ((continuousOn_const.sub h.continuousOn_I).sub
      h.continuousOn_R)).sub continuousOn_const) (fun τ hτ => h.sol.infected τ hτ) h.hI0 ht

private theorem B_ge {t : ℝ} (ht : 0 ≤ t) :
    Finset.univ.inf' Finset.univ_nonempty P.β ≤ P.β ⬝ᵥ x t := by
  calc Finset.univ.inf' Finset.univ_nonempty P.β
      = ∑ i, Finset.univ.inf' Finset.univ_nonempty P.β * x t i := by
        rw [← Finset.mul_sum, h.sum_x ht, mul_one]
    _ ≤ ∑ i, P.β i * x t i := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_right (Finset.inf'_le _ (Finset.mem_univ i)) (h.x_nonneg ht i)

private theorem βlow_pos : 0 < Finset.univ.inf' Finset.univ_nonempty P.β := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty P.β
  rw [hi]; exact h.hβ i

-- The derivative of the Lyapunov function `W = 𝒮(x, p̃) / κ + 𝒮_EPG(I, R, 𝓑)` at positive times,
-- with `p̃ = q β⃗ + p₀`.
private theorem hasDerivAt_W {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun τ => P.κ⁻¹ * storage Q (x τ) (q τ • P.β + P.payoffBase) +
        P.epgStorage (I τ) (R τ) (P.β ⬝ᵥ x τ))
      (-(P.κ⁻¹ * ((choice Q (q t • P.β + P.payoffBase) - x t) ⬝ᵥ (q t • P.β + P.payoffBase) -
          fderiv ℝ Q (x t) (choice Q (q t • P.β + P.payoffBase) - x t)) +
        (P.β ⬝ᵥ x t * I t - P.η * (P.β ⬝ᵥ x t - P.σ)) ^ 2 +
        P.ω / P.γ * (P.β ⬝ᵥ x t * R t - (1 - P.η) * (P.β ⬝ᵥ x t - P.σ)) ^ 2)) t := by
  have hx := h.x_deriv ht.le
  have hq := h.sol.planner t ht.le
  have hp := (hq.smul_const P.β).add_const P.payoffBase
  have hS := hasDerivWithinAt_storage h.hQ hx hp (h.x_mem ht)
  have hBd := Real.hasDerivWithinAt_dotProduct P.β hx
  have hE := hasDerivWithinAt_epgStorage (P := P) (B := fun τ => P.β ⬝ᵥ x τ)
    (h.sol.infected t ht.le) (h.sol.recovered t ht.le) hBd (h.I_pos ht.le) (h.B_pos ht.le)
    (h.B_gt ht.le) h.hγ h.hω h.hκ.ne'
  have htot := ((hS.const_mul P.κ⁻¹).add hE).hasDerivAt (Ici_mem_nhds ht)
  refine htot.congr_deriv ?_
  simp only [dotProduct_smul, smul_eq_mul]
  rw [dotProduct_comm P.β (choice Q (q t • P.β + P.payoffBase) - x t)]
  have hκ := h.hκ.ne'
  field_simp
  ring

-- The equilibrium planner state, under the standing hypotheses.
private theorem exists_qbar :
    StrictMono (fun q' : ℝ => P.β ⬝ᵥ choice Q (q' • P.β + P.payoffBase)) ∧
      ∃ qbar : ℝ, P.β ⬝ᵥ choice Q (qbar • P.β + P.payoffBase) = P.βbar :=
  exists_qbar_of h.hQ h.hlo h.hhi

-- First stage of the convergence proof: the Lyapunov function forces `𝒮(x, p̃) → 0`,
-- `I - Î → 0` and `R - R̂ → 0`, and the planner's rate is `κ (υ² (β̄ - 𝓑) + ε₁)` with `ε₁ → 0`.
set_option maxHeartbeats 1600000 in
-- the proof is one long chain of estimates on the solution
private theorem stage1 :
    Tendsto (fun t => storage Q (x t) (q t • P.β + P.payoffBase)) atTop (𝓝 0) ∧
      (∃ ε₁ : ℝ → ℝ, Tendsto ε₁ atTop (𝓝 0) ∧
        ∀ t, 0 < t → HasDerivAt q (P.κ * (P.υ ^ 2 * (P.βbar - P.β ⬝ᵥ x t) + ε₁ t)) t) ∧
      Tendsto (fun t => I t - P.Ihat (P.β ⬝ᵥ x t)) atTop (𝓝 0) ∧
      Tendsto (fun t => R t - P.Rhat (P.β ⬝ᵥ x t)) atTop (𝓝 0) := by
  -- a function whose square tends to `0` tends to `0`
  have tendsto_zero_of_sq : ∀ f : ℝ → ℝ, Tendsto (fun t => f t ^ 2) atTop (𝓝 0) →
      Tendsto f atTop (𝓝 0) := by
    intro f hf
    have h1 : Tendsto (fun t => √(f t ^ 2)) atTop (𝓝 0) := by simpa using hf.sqrt
    refine squeeze_zero_norm' (Eventually.of_forall fun t => ?_) h1
    rw [Real.sqrt_sq_eq_abs, Real.norm_eq_abs]
  set p₀ := P.payoffBase with hp₀
  set B : ℝ → ℝ := fun t => P.β ⬝ᵥ x t with hB
  set y : ℝ → Fin n → ℝ := fun t => choice Q (q t • P.β + p₀) with hy
  set S : ℝ → ℝ := fun t => storage Q (x t) (q t • P.β + p₀) with hS
  set X : ℝ → ℝ := fun t => B t * I t - P.η * (B t - P.σ) with hX
  set Y : ℝ → ℝ := fun t => B t * R t - (1 - P.η) * (B t - P.σ) with hY
  set Vt : ℝ → ℝ := fun t => volterra (P.η * (B t - P.σ)) (B t * I t) with hVt
  set W : ℝ → ℝ := fun t => P.κ⁻¹ * S t + P.epgStorage (I t) (R t) (B t) with hW
  set DS : ℝ → ℝ := fun t => (y t - x t) ⬝ᵥ (q t • P.β + p₀) - fderiv ℝ Q (x t) (y t - x t)
    with hDS
  set D : ℝ → ℝ := fun t => P.κ⁻¹ * DS t + X t ^ 2 + P.ω / P.γ * Y t ^ 2 with hD
  have hκ := h.hκ
  have hγ := h.hγ
  have hω := h.hω
  have hη := h.hη
  have hη1 := h.hη1
  have hυ := h.hυ
  have hκi : 0 < P.κ⁻¹ := inv_pos.mpr hκ
  have hWd : ∀ t, 0 < t → HasDerivAt W (-D t) t := fun t ht => h.hasDerivAt_W ht
  have hWeq : ∀ t, W t = P.κ⁻¹ * S t + (Vt t + 1 / (2 * P.γ) * Y t ^ 2 +
      P.υ ^ 2 / 2 * (B t - P.βbar) ^ 2) := fun t => rfl
  have hS0 : ∀ t, 0 < t → 0 ≤ S t := fun t ht => storage_nonneg h.hQ (h.x_mem ht) _
  have hSDS : ∀ t, 0 < t → S t ≤ DS t := fun t ht => storage_le h.hQ (h.x_mem ht) _
  have hB0 : ∀ t, 0 ≤ t → 0 < B t := fun t ht => h.B_pos ht
  have hBσ : ∀ t, 0 ≤ t → P.σ < B t := fun t ht => h.B_gt ht
  have hBmin : ∀ t, 0 ≤ t → Bmin ≤ B t := h.hB
  have hI0 : ∀ t, 0 ≤ t → 0 < I t := fun t ht => h.I_pos ht
  have ha0 : ∀ t, 0 ≤ t → 0 < P.η * (B t - P.σ) := fun t ht =>
    mul_pos hη (by linarith [hBσ t ht])
  have hu0 : ∀ t, 0 ≤ t → 0 < B t * I t := fun t ht => mul_pos (hB0 t ht) (hI0 t ht)
  have hVt0 : ∀ t, 0 ≤ t → 0 ≤ Vt t := fun t ht => volterra_nonneg (ha0 t ht) (hu0 t ht)
  have hW0 : ∀ t, 0 < t → 0 ≤ W t := by
    intro t ht
    rw [hWeq]
    have h1 : 0 ≤ P.κ⁻¹ * S t := mul_nonneg hκi.le (hS0 t ht)
    have h2 : 0 ≤ 1 / (2 * P.γ) * Y t ^ 2 := by positivity
    have h3 : 0 ≤ P.υ ^ 2 / 2 * (B t - P.βbar) ^ 2 := by positivity
    linarith [hVt0 t ht.le]
  have hD0 : ∀ t, 0 < t → 0 ≤ D t := by
    intro t ht
    have h1 : 0 ≤ P.κ⁻¹ * DS t := mul_nonneg hκi.le ((hS0 t ht).trans (hSDS t ht))
    have h2 : 0 ≤ P.ω / P.γ * Y t ^ 2 := by positivity
    have h3 := sq_nonneg (X t)
    change 0 ≤ P.κ⁻¹ * DS t + X t ^ 2 + P.ω / P.γ * Y t ^ 2
    linarith
  -- `W` is nonincreasing at positive times
  have hWle : ∀ s t, 0 < s → s ≤ t → W t ≤ W s := by
    intro s t hs hst
    exact image_le_of_deriv_right_le_deriv_boundary (f := W) (f' := fun τ => -D τ)
      (fun τ hτ => (hWd τ (by linarith [hτ.1])).continuousAt.continuousWithinAt)
      (fun τ hτ => (hWd τ (by linarith [hτ.1])).hasDerivWithinAt)
      (B := fun _ => W s) (B' := fun _ => 0) le_rfl continuousOn_const
      (fun τ _ => hasDerivWithinAt_const _ _ _)
      (fun τ hτ => by linarith [hD0 τ (by linarith [hτ.1])]) ⟨hst, le_rfl⟩
  have hWanti : AntitoneOn W (Ici 1) := fun s hs t _ hst =>
    hWle s t (by linarith [mem_Ici.1 hs]) hst
  -- bounds from `W ≤ W 1`
  set α := W 1 with hα
  have hα0 : 0 ≤ α := hW0 1 one_pos
  have hWα : ∀ t, 1 ≤ t → W t ≤ α := fun t ht => hWle 1 t one_pos ht
  have hVα : ∀ t, 1 ≤ t → Vt t ≤ α := by
    intro t ht
    have h0 := hWα t ht
    rw [hWeq] at h0
    have h1 : 0 ≤ P.κ⁻¹ * S t := mul_nonneg hκi.le (hS0 t (by linarith))
    have h2 : 0 ≤ 1 / (2 * P.γ) * Y t ^ 2 := by positivity
    have h3 : 0 ≤ P.υ ^ 2 / 2 * (B t - P.βbar) ^ 2 := by positivity
    linarith
  have hYα : ∀ t, 1 ≤ t → Y t ^ 2 ≤ 2 * P.γ * α := by
    intro t ht
    have h0 := hWα t ht
    rw [hWeq] at h0
    have h1 : 0 ≤ P.κ⁻¹ * S t := mul_nonneg hκi.le (hS0 t (by linarith))
    have h3 : 0 ≤ P.υ ^ 2 / 2 * (B t - P.βbar) ^ 2 := by positivity
    have h4 := hVt0 t (by linarith)
    have h5 : 1 / (2 * P.γ) * Y t ^ 2 ≤ α := by linarith
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)] at h5
    linarith
  set Bsup := ∑ i, P.β i with hBsup
  set βlow := Finset.univ.inf' Finset.univ_nonempty P.β with hβlow_def
  have hβlow : 0 < βlow := h.βlow_pos
  have hBlo : ∀ t, 0 ≤ t → βlow ≤ B t := fun t ht => h.B_ge ht
  have hBhi : ∀ t, 0 ≤ t → B t ≤ Bsup := fun t ht => h.B_le ht
  have hBsup0 : 0 < Bsup := lt_of_lt_of_le (hB0 0 le_rfl) (hBhi 0 le_rfl)
  set alo := P.η * (Bmin - P.σ) with halo_def
  set ahi := P.η * (Bsup - P.σ) with hahi_def
  have halo : 0 < alo := mul_pos hη (by linarith [h.hσB])
  have hahat : ∀ t, 0 ≤ t → alo ≤ P.η * (B t - P.σ) ∧ P.η * (B t - P.σ) ≤ ahi := by
    intro t ht
    constructor
    · exact mul_le_mul_of_nonneg_left (by linarith [hBmin t ht]) hη.le
    · exact mul_le_mul_of_nonneg_left (by linarith [hBhi t ht]) hη.le
  set δ₁ := alo * Real.exp (-(α + alo) / alo) with hδ₁_def
  have hδ₁ : 0 < δ₁ := mul_pos halo (Real.exp_pos _)
  have hIlo : ∀ t, 1 ≤ t → δ₁ ≤ B t * I t := by
    intro t ht
    have ht0 : (0 : ℝ) ≤ t := by linarith
    have ha := hahat t ht0
    have hapos := ha0 t ht0
    have h1 := le_of_volterra_le hapos (hu0 t ht0) (hVα t ht)
    have h2 : δ₁ ≤ P.η * (B t - P.σ) * Real.exp (-(α + P.η * (B t - P.σ)) /
        (P.η * (B t - P.σ))) := by
      apply mul_le_mul ha.1 _ (Real.exp_pos _).le hapos.le
      apply Real.exp_le_exp.2
      have e1 : -(α + alo) / alo = -(α / alo) - 1 := by
        rw [neg_div, add_div, div_self halo.ne']; ring
      have e2 : -(α + P.η * (B t - P.σ)) / (P.η * (B t - P.σ)) =
          -(α / (P.η * (B t - P.σ))) - 1 := by
        rw [neg_div, add_div, div_self hapos.ne']; ring
      rw [e1, e2]
      have : α / (P.η * (B t - P.σ)) ≤ α / alo := div_le_div_of_nonneg_left hα0 halo ha.1
      linarith
    linarith
  have hIhi : ∀ t, 1 ≤ t → B t * I t ≤ 2 * (α + ahi) := by
    intro t ht
    have ht0 : (0 : ℝ) ≤ t := by linarith
    have h1 := le_two_mul_of_volterra_le (ha0 t ht0) (hu0 t ht0) (hVα t ht)
    linarith [(hahat t ht0).2]
  -- `g = W - υ² (𝓑 - β̄)² / 2`
  set g : ℝ → ℝ := fun t => P.κ⁻¹ * S t + Vt t + 1 / (2 * P.γ) * Y t ^ 2 with hg
  have hgW : ∀ t, g t = W t - P.υ ^ 2 / 2 * (B t - P.βbar) ^ 2 := by
    intro t; rw [hWeq]; simp only [g]; ring
  have hg0 : ∀ t, 1 ≤ t → 0 ≤ g t := by
    intro t ht
    have h1 : 0 ≤ P.κ⁻¹ * S t := mul_nonneg hκi.le (hS0 t (by linarith))
    have h2 : 0 ≤ 1 / (2 * P.γ) * Y t ^ 2 := by positivity
    have h3 := hVt0 t (by linarith)
    change 0 ≤ P.κ⁻¹ * S t + Vt t + 1 / (2 * P.γ) * Y t ^ 2
    linarith
  -- `𝓑` is Lipschitz in time
  set Lβ := ∑ i, |P.β i| with hLβ
  have hBd : ∀ t, 0 ≤ t → HasDerivWithinAt B (P.β ⬝ᵥ (y t - x t)) (Ici 0) t :=
    fun t ht => Real.hasDerivWithinAt_dotProduct P.β (h.x_deriv ht)
  have hBdb : ∀ t, 0 ≤ t → |P.β ⬝ᵥ (y t - x t)| ≤ Lβ := by
    intro t ht
    have hy1 := (choice_spec h.hQ (q t • P.β + p₀)).1
    calc |P.β ⬝ᵥ (y t - x t)| ≤ ∑ i, |P.β i * (y t - x t) i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, |P.β i| := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [abs_mul]
        have hyi0 := (hy1.1 i).le
        have hyi1 : y t i ≤ 1 := by
          rw [← hy1.2]; exact Finset.single_le_sum (fun j _ => (hy1.1 j).le) (Finset.mem_univ i)
        have hxi0 := h.x_nonneg ht i
        have hxi1 := h.x_le_one ht i
        have : |(y t - x t) i| ≤ 1 := by
          rw [Pi.sub_apply, abs_le]; constructor <;> linarith
        calc |P.β i| * |(y t - x t) i| ≤ |P.β i| * 1 := by gcongr
          _ = |P.β i| := mul_one _
  have hBlip : ∀ s t, 0 ≤ s → s ≤ t → |B t - B s| ≤ Lβ * (t - s) := by
    intro s t hs hst
    have := norm_image_sub_le_of_norm_deriv_right_le_segment (f := B)
      (f' := fun τ => P.β ⬝ᵥ (y τ - x τ)) (C := Lβ)
      (h.continuousOn_B.mono fun τ hτ => le_trans hs hτ.1)
      (fun τ hτ => (hBd τ (le_trans hs hτ.1)).mono (Ici_subset_Ici.2 (le_trans hs hτ.1)))
      (fun τ hτ => by rw [Real.norm_eq_abs]; exact hBdb τ (le_trans hs hτ.1)) t ⟨hst, le_rfl⟩
    simpa [Real.norm_eq_abs] using this
  set M := P.υ ^ 2 * (Bsup + |P.βbar|) * Lβ with hM
  have hgM : ∀ s t, 1 ≤ s → s ≤ t → g t - g s ≤ M * (t - s) := by
    intro s t hs hst
    rw [hgW, hgW]
    have h1 := hWle s t (by linarith) hst
    have h2 := hBlip s t (by linarith) hst
    have hBs := hBhi s (by linarith)
    have hBt := hBhi t (by linarith)
    have hBs0 := hB0 s (by linarith)
    have hBt0 := hB0 t (by linarith)
    have h3 : (B s - P.βbar) ^ 2 - (B t - P.βbar) ^ 2 ≤
        |B t - B s| * (2 * (Bsup + |P.βbar|)) := by
      have e : (B s - P.βbar) ^ 2 - (B t - P.βbar) ^ 2 =
          (B s - B t) * (B s + B t - 2 * P.βbar) := by ring
      rw [e]
      have h4 : |B s + B t - 2 * P.βbar| ≤ 2 * (Bsup + |P.βbar|) := by
        rw [abs_le]; constructor <;> linarith [le_abs_self P.βbar, neg_abs_le P.βbar]
      calc (B s - B t) * (B s + B t - 2 * P.βbar)
          ≤ |B s - B t| * |B s + B t - 2 * P.βbar| := by
            rw [← abs_mul]; exact le_abs_self _
        _ ≤ |B t - B s| * (2 * (Bsup + |P.βbar|)) := by
            rw [abs_sub_comm]; gcongr
    have h5 : |B t - B s| * (2 * (Bsup + |P.βbar|)) ≤
        Lβ * (t - s) * (2 * (Bsup + |P.βbar|)) := by
      gcongr
    have h6 : P.υ ^ 2 / 2 * ((B s - P.βbar) ^ 2 - (B t - P.βbar) ^ 2) ≤
        P.υ ^ 2 / 2 * (Lβ * (t - s) * (2 * (Bsup + |P.βbar|))) :=
      mul_le_mul_of_nonneg_left (h3.trans h5) (by positivity)
    have e2 : P.υ ^ 2 / 2 * (Lβ * (t - s) * (2 * (Bsup + |P.βbar|))) = M * (t - s) := by
      rw [hM]; ring
    nlinarith
  -- the dissipation `D` dominates `g`
  set K := max (max 1 δ₁⁻¹) (2 * P.ω)⁻¹ with hK
  have hK1 : 1 ≤ K := (le_max_left _ _).trans (le_max_left _ _)
  have hKδ : δ₁⁻¹ ≤ K := (le_max_right _ _).trans (le_max_left _ _)
  have hKω : (2 * P.ω)⁻¹ ≤ K := le_max_right _ _
  have hK0 : 0 < K := lt_of_lt_of_le one_pos hK1
  have hDg : ∀ t, 1 ≤ t → g t ≤ K * D t := by
    intro t ht
    have ht0 : 0 < t := by linarith
    have e1 : P.κ⁻¹ * S t ≤ K * (P.κ⁻¹ * DS t) := by
      have h1 : P.κ⁻¹ * S t ≤ P.κ⁻¹ * DS t := mul_le_mul_of_nonneg_left (hSDS t ht0) hκi.le
      have hDS0 : 0 ≤ P.κ⁻¹ * DS t := mul_nonneg hκi.le ((hS0 t ht0).trans (hSDS t ht0))
      nlinarith
    have e2 : Vt t ≤ K * X t ^ 2 := by
      have h1 := MathlibExt.Biology.Epidemiology.SISVaccination.volterra_le_sq_div
        (ha0 t ht0.le) (hu0 t ht0.le)
      have h2 : (B t * I t - P.η * (B t - P.σ)) ^ 2 / (B t * I t) ≤ X t ^ 2 / δ₁ :=
        div_le_div_of_nonneg_left (sq_nonneg _) hδ₁ (hIlo t ht)
      have h3 : X t ^ 2 / δ₁ = δ₁⁻¹ * X t ^ 2 := by ring
      have h4 : δ₁⁻¹ * X t ^ 2 ≤ K * X t ^ 2 := mul_le_mul_of_nonneg_right hKδ (sq_nonneg _)
      have h5 : Vt t ≤ (B t * I t - P.η * (B t - P.σ)) ^ 2 / (B t * I t) := h1
      linarith
    have e3 : 1 / (2 * P.γ) * Y t ^ 2 ≤ K * (P.ω / P.γ * Y t ^ 2) := by
      have : 1 / (2 * P.γ) * Y t ^ 2 = (2 * P.ω)⁻¹ * (P.ω / P.γ * Y t ^ 2) := by
        field_simp
      rw [this]
      exact mul_le_mul_of_nonneg_right hKω (by positivity)
    have : K * D t = K * (P.κ⁻¹ * DS t) + K * X t ^ 2 + K * (P.ω / P.γ * Y t ^ 2) := by
      simp only [D]; ring
    rw [this]
    change P.κ⁻¹ * S t + Vt t + 1 / (2 * P.γ) * Y t ^ 2 ≤ _
    linarith
  have hdis : ∀ ε > 0, ∃ δ > 0, ∀ s t, 1 ≤ s → s ≤ t → (∀ τ ∈ Icc s t, ε ≤ g τ) →
      W t ≤ W s - δ * (t - s) := by
    intro ε hε
    refine ⟨ε / K, div_pos hε hK0, fun s t hs hst hgε => ?_⟩
    have := image_le_of_deriv_right_le_deriv_boundary (f := W) (f' := fun τ => -D τ)
      (a := s) (b := t)
      (fun τ hτ => (hWd τ (by linarith [hτ.1])).continuousAt.continuousWithinAt)
      (fun τ hτ => (hWd τ (by linarith [hτ.1])).hasDerivWithinAt)
      (B := fun τ => W s - ε / K * (τ - s)) (B' := fun _ => -(ε / K)) (by simp)
      (by fun_prop)
      (fun τ _ => by
        simpa using ((((hasDerivAt_id τ).sub_const s).const_mul (ε / K)).const_sub
          (W s)).hasDerivWithinAt)
      (fun τ hτ => by
        have hτ1 : 1 ≤ τ := by linarith [hτ.1]
        have h1 := hDg τ hτ1
        have h2 := hgε τ ⟨hτ.1, hτ.2.le⟩
        have h3 : ε / K ≤ D τ := by
          rw [div_le_iff₀ hK0, mul_comm]; exact h2.trans h1
        exact neg_le_neg h3)
      ⟨hst, le_rfl⟩
    simpa using this
  have hg_lim : Tendsto g atTop (𝓝 0) :=
    tendsto_zero_of_dissipation (t₀ := 1) (m := 0) hWanti (fun t ht => hW0 t (by linarith))
      hg0 hgM hdis
  have hev1 : ∀ᶠ t in atTop, (1 : ℝ) ≤ t := eventually_ge_atTop 1
  -- consequences of `g → 0`
  have hS_lim : Tendsto S atTop (𝓝 0) := by
    have hlim : Tendsto (fun t => P.κ * g t) atTop (𝓝 0) := by
      have h' := hg_lim.const_mul P.κ; rwa [mul_zero] at h'
    refine squeeze_zero' (g := fun t => P.κ * g t) (hev1.mono fun t ht => hS0 t (by linarith))
      (hev1.mono fun t ht => ?_) hlim
    have h1 : P.κ⁻¹ * S t ≤ g t := by
      have := hVt0 t (by linarith)
      have h2 : 0 ≤ 1 / (2 * P.γ) * Y t ^ 2 := by positivity
      change P.κ⁻¹ * S t ≤ P.κ⁻¹ * S t + Vt t + 1 / (2 * P.γ) * Y t ^ 2
      linarith
    have : S t = P.κ * (P.κ⁻¹ * S t) := by field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_left h1 hκ.le
  have hVt_lim : Tendsto Vt atTop (𝓝 0) := by
    refine squeeze_zero' (g := g) (hev1.mono fun t ht => hVt0 t (by linarith))
      (hev1.mono fun t ht => ?_) hg_lim
    have h1 : 0 ≤ P.κ⁻¹ * S t := mul_nonneg hκi.le (hS0 t (by linarith))
    have h2 : 0 ≤ 1 / (2 * P.γ) * Y t ^ 2 := by positivity
    change Vt t ≤ P.κ⁻¹ * S t + Vt t + 1 / (2 * P.γ) * Y t ^ 2
    linarith
  have hY_lim : Tendsto Y atTop (𝓝 0) := by
    have hlim : Tendsto (fun t => 2 * P.γ * g t) atTop (𝓝 0) := by
      have h' := hg_lim.const_mul (2 * P.γ); rwa [mul_zero] at h'
    refine tendsto_zero_of_sq _ (squeeze_zero' (g := fun t => 2 * P.γ * g t)
      (Eventually.of_forall fun t => sq_nonneg (Y t)) (hev1.mono fun t ht => ?_) hlim)
    have h1 : 0 ≤ P.κ⁻¹ * S t := mul_nonneg hκi.le (hS0 t (by linarith))
    have h3 := hVt0 t (by linarith)
    have : 2 * P.γ * g t = 2 * P.γ * (P.κ⁻¹ * S t + Vt t) + Y t ^ 2 := by
      simp only [g]; field_simp
    rw [this]
    have : 0 ≤ 2 * P.γ * (P.κ⁻¹ * S t + Vt t) := by positivity
    linarith
  set M₁ := max (2 * (α + ahi)) ahi with hM₁
  have hX_lim : Tendsto X atTop (𝓝 0) := by
    have hlim : Tendsto (fun t => 2 * M₁ * Vt t) atTop (𝓝 0) := by
      have h' := hVt_lim.const_mul (2 * M₁); rwa [mul_zero] at h'
    refine tendsto_zero_of_sq _ (squeeze_zero' (g := fun t => 2 * M₁ * Vt t)
      (Eventually.of_forall fun t => sq_nonneg (X t)) (hev1.mono fun t ht => ?_) hlim)
    have ht0 : (0 : ℝ) ≤ t := by linarith
    exact sq_le_volterra (ha0 t ht0) (hu0 t ht0) ((hahat t ht0).2.trans (le_max_right _ _))
      ((hIhi t ht).trans (le_max_left _ _))
  have hIIhat : ∀ t, 0 ≤ t → I t - P.Ihat (B t) = X t / B t := by
    intro t ht
    have := (hB0 t ht).ne'
    simp only [Parameters.Ihat, X]
    field_simp
  have hRRhat : ∀ t, 0 ≤ t → R t - P.Rhat (B t) = Y t / B t := by
    intro t ht
    have := (hB0 t ht).ne'
    simp only [Parameters.Rhat, Y]
    field_simp
  have hIhat_lim : Tendsto (fun t => I t - P.Ihat (B t)) atTop (𝓝 0) := by
    have hlim : Tendsto (fun t => |X t| / βlow) atTop (𝓝 0) := by
      have h' := hX_lim.abs.div_const βlow; rwa [abs_zero, zero_div] at h'
    refine squeeze_zero_norm' (a := fun t => |X t| / βlow) (hev1.mono fun t ht => ?_) hlim
    rw [hIIhat t (by linarith), Real.norm_eq_abs, abs_div, abs_of_pos (hB0 t (by linarith))]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hβlow (hBlo t (by linarith))
  have hRhat_lim : Tendsto (fun t => R t - P.Rhat (B t)) atTop (𝓝 0) := by
    have hlim : Tendsto (fun t => |Y t| / βlow) atTop (𝓝 0) := by
      have h' := hY_lim.abs.div_const βlow; rwa [abs_zero, zero_div] at h'
    refine squeeze_zero_norm' (a := fun t => |Y t| / βlow) (hev1.mono fun t ht => ?_) hlim
    rw [hRRhat t (by linarith), Real.norm_eq_abs, abs_div, abs_of_pos (hB0 t (by linarith))]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hβlow (hBlo t (by linarith))
  -- lower bounds for `I` and `Î`
  set ℓ := min (δ₁ / Bsup) (alo / Bsup) with hℓ
  have hℓ0 : 0 < ℓ := lt_min (div_pos hδ₁ hBsup0) (div_pos halo hBsup0)
  have hIℓ : ∀ t, 1 ≤ t → ℓ ≤ I t := by
    intro t ht
    have ht0 : (0 : ℝ) ≤ t := by linarith
    have h1 : δ₁ / Bsup ≤ I t := by
      rw [div_le_iff₀ hBsup0]
      have := hIlo t ht
      nlinarith [hBhi t ht0, hI0 t ht0]
    exact (min_le_left _ _).trans h1
  have hIhatℓ : ∀ t, 1 ≤ t → ℓ ≤ P.Ihat (B t) := by
    intro t ht
    have ht0 : (0 : ℝ) ≤ t := by linarith
    have e : P.Ihat (B t) = P.η * (B t - P.σ) / B t := by
      have := (hB0 t ht0).ne'
      simp only [Parameters.Ihat]; field_simp
    rw [e]
    have h1 : alo / Bsup ≤ P.η * (B t - P.σ) / B t := by
      calc alo / Bsup ≤ P.η * (B t - P.σ) / Bsup := by gcongr; exact (hahat t ht0).1
        _ ≤ P.η * (B t - P.σ) / B t :=
          div_le_div_of_nonneg_left (ha0 t ht0).le (hB0 t ht0) (hBhi t ht0)
    exact (min_le_right _ _).trans h1
  have hlog_lim : Tendsto (fun t => Real.log (I t) - Real.log (P.Ihat (B t))) atTop (𝓝 0) := by
    have hlim : Tendsto (fun t => |I t - P.Ihat (B t)| / ℓ) atTop (𝓝 0) := by
      have h' := hIhat_lim.abs.div_const ℓ; rwa [abs_zero, zero_div] at h'
    refine squeeze_zero_norm' (a := fun t => |I t - P.Ihat (B t)| / ℓ)
      (hev1.mono fun t ht => ?_) hlim
    rw [Real.norm_eq_abs]
    exact Real.abs_log_sub_log_le hℓ0 (hIℓ t ht) (hIhatℓ t ht)
  -- `R` is bounded
  set Rb := (2 * P.γ * α + 1 + (Bsup + |P.σ|)) / βlow with hRb
  have hRb : ∀ t, 1 ≤ t → |R t| ≤ Rb := by
    intro t ht
    have ht0 : (0 : ℝ) ≤ t := by linarith
    have hY1 : |Y t| ≤ 2 * P.γ * α + 1 := by
      have := hYα t ht
      by_cases hy1 : |Y t| ≤ 1
      · have : 0 ≤ 2 * P.γ * α := by positivity
        linarith
      · push Not at hy1
        have : |Y t| ≤ Y t ^ 2 := by
          rw [← sq_abs]; nlinarith
        linarith
    have eR : R t = (Y t + (1 - P.η) * (B t - P.σ)) / B t := by
      have := (hB0 t ht0).ne'
      simp only [Y]; field_simp; ring
    rw [eR, abs_div, abs_of_pos (hB0 t ht0)]
    have h2 : |Y t + (1 - P.η) * (B t - P.σ)| ≤ 2 * P.γ * α + 1 + (Bsup + |P.σ|) := by
      have h3 : |(1 - P.η) * (B t - P.σ)| ≤ Bsup + |P.σ| := by
        rw [abs_mul, abs_of_pos (by linarith : 0 < 1 - P.η)]
        have : |B t - P.σ| ≤ Bsup + |P.σ| := by
          rw [abs_le]; constructor <;> linarith [hBhi t ht0, hB0 t ht0, le_abs_self P.σ,
            neg_abs_le P.σ]
        nlinarith [abs_nonneg (B t - P.σ)]
      calc |Y t + (1 - P.η) * (B t - P.σ)| ≤ |Y t| + |(1 - P.η) * (B t - P.σ)| := abs_add_le _ _
        _ ≤ _ := by linarith
    calc |Y t + (1 - P.η) * (B t - P.σ)| / B t
        ≤ (2 * P.γ * α + 1 + (Bsup + |P.σ|)) / B t :=
          div_le_div_of_nonneg_right h2 (hB0 t ht0).le
      _ ≤ Rb := div_le_div_of_nonneg_left (by positivity) hβlow (hBlo t ht0)
  -- the planner's error term
  set ε₁ : ℝ → ℝ := fun t => (P.Ihat (B t) - I t) +
    P.η * (Real.log (I t) - Real.log (P.Ihat (B t))) +
    B t / P.γ * (R t - P.Rhat (B t)) * (1 - P.η - R t) with hε₁
  have hε₁_lim : Tendsto ε₁ atTop (𝓝 0) := by
    have h1 : Tendsto (fun t => P.Ihat (B t) - I t) atTop (𝓝 0) := by
      have h' := hIhat_lim.neg; rw [neg_zero] at h'
      exact h'.congr fun t => by ring
    have h2 : Tendsto (fun t => P.η * (Real.log (I t) - Real.log (P.Ihat (B t)))) atTop (𝓝 0) :=
      by have h' := hlog_lim.const_mul P.η; rwa [mul_zero] at h'
    have h3 : Tendsto (fun t => B t / P.γ * (R t - P.Rhat (B t)) * (1 - P.η - R t)) atTop
        (𝓝 0) := by
      have hlim : Tendsto (fun t => Bsup / P.γ * (2 + Rb) * |R t - P.Rhat (B t)|) atTop (𝓝 0) := by
        have h' := hRhat_lim.abs.const_mul (Bsup / P.γ * (2 + Rb))
        rwa [abs_zero, mul_zero] at h'
      refine squeeze_zero_norm' (a := fun t => Bsup / P.γ * (2 + Rb) * |R t - P.Rhat (B t)|)
        (hev1.mono fun t ht => ?_) hlim
      have ht0 : (0 : ℝ) ≤ t := by linarith
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_of_pos (hB0 t ht0),
        abs_of_pos hγ]
      have hb1 : B t / P.γ ≤ Bsup / P.γ := by gcongr; exact hBhi t ht0
      have hb2 : |1 - P.η - R t| ≤ 2 + Rb := by
        have := hRb t ht
        rw [abs_le] at this ⊢; constructor <;> linarith
      calc B t / P.γ * |R t - P.Rhat (B t)| * |1 - P.η - R t|
          ≤ Bsup / P.γ * |R t - P.Rhat (B t)| * (2 + Rb) := by gcongr
        _ = Bsup / P.γ * (2 + Rb) * |R t - P.Rhat (B t)| := by ring
    have h' := (h1.add h2).add h3
    rw [add_zero, add_zero] at h'
    exact h'
  have hqd : ∀ t, 0 < t → HasDerivAt q (P.κ * (P.υ ^ 2 * (P.βbar - B t) + ε₁ t)) t := by
    intro t ht
    refine ((h.sol.planner t ht.le).hasDerivAt (Ici_mem_nhds ht)).congr_deriv ?_
    simp only [Parameters.plannerRate, ε₁, B]
    ring
  exact ⟨hS_lim, ⟨ε₁, hε₁_lim, hqd⟩, hIhat_lim, hRhat_lim⟩

-- Second stage: the planner's state stays bounded, the population state approaches the choice,
-- and everything converges.
set_option maxHeartbeats 800000 in
-- the proof is one long chain of estimates on the solution
private theorem stage2
    (hS_lim : Tendsto (fun t => storage Q (x t) (q t • P.β + P.payoffBase)) atTop (𝓝 0))
    {ε₁ : ℝ → ℝ} (hε₁ : Tendsto ε₁ atTop (𝓝 0))
    (hqd : ∀ t, 0 < t → HasDerivAt q (P.κ * (P.υ ^ 2 * (P.βbar - P.β ⬝ᵥ x t) + ε₁ t)) t)
    (hIl : Tendsto (fun t => I t - P.Ihat (P.β ⬝ᵥ x t)) atTop (𝓝 0))
    (hRl : Tendsto (fun t => R t - P.Rhat (P.β ⬝ᵥ x t)) atTop (𝓝 0)) :
    ∃ qbar : ℝ, (∀ q' : ℝ, P.β ⬝ᵥ choice Q (q' • P.β + P.payoffBase) = P.βbar ↔ q' = qbar) ∧
      Tendsto q atTop (𝓝 qbar) ∧ Tendsto (fun t => P.β ⬝ᵥ x t) atTop (𝓝 P.βbar) ∧
      Tendsto I atTop (𝓝 (P.η * (1 - P.σ / P.βbar))) ∧
      Tendsto R atTop (𝓝 ((1 - P.η) * (1 - P.σ / P.βbar))) ∧
      Tendsto x atTop (𝓝 (choice Q (qbar • P.β + P.payoffBase))) := by
  obtain ⟨hφmono, qbar, hqbar⟩ := h.exists_qbar
  set p₀ := P.payoffBase with hp₀
  set φ : ℝ → ℝ := fun q' => P.β ⬝ᵥ choice Q (q' • P.β + p₀) with hφ
  have hφc : Continuous φ :=
    continuous_const.dotProduct ((continuous_choice h.hQ).comp
      (show Continuous fun q' : ℝ => q' • P.β + p₀ by fun_prop))
  set B : ℝ → ℝ := fun t => P.β ⬝ᵥ x t with hB
  set y : ℝ → Fin n → ℝ := fun t => choice Q (q t • P.β + p₀) with hy
  set S : ℝ → ℝ := fun t => storage Q (x t) (q t • P.β + p₀) with hS
  have hκ := h.hκ
  have hυ := h.hυ
  obtain ⟨mQ, hmQ⟩ := exists_forall_le_perturbation h.hQ
  set Np := ∑ i, |p₀ i| with hNp
  have hNp0 : 0 ≤ Np := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hSlow : ∀ z ∈ simplexInterior (Fin n), ∀ t, 0 < t →
      q t * (P.β ⬝ᵥ z - B t) - Np - Q z + mQ ≤ S t := by
    intro z hz t ht
    have h1 := (choice_spec h.hQ (q t • P.β + p₀)).2 z hz
    have h2 := hmQ (x t) (h.x_mem ht)
    have h3 : -Np ≤ (z - x t) ⬝ᵥ p₀ := by
      have : |(z - x t) ⬝ᵥ p₀| ≤ Np := by
        calc |(z - x t) ⬝ᵥ p₀| ≤ ∑ i, |(z - x t) i * p₀ i| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i, |p₀ i| := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [abs_mul]
            have hz0 := (hz.1 i).le
            have hz1 : z i ≤ 1 := by
              rw [← hz.2]; exact Finset.single_le_sum (fun j _ => (hz.1 j).le) (Finset.mem_univ i)
            have hx0 := h.x_nonneg ht.le i
            have hx1 := h.x_le_one ht.le i
            have : |(z - x t) i| ≤ 1 := by
              rw [Pi.sub_apply, abs_le]; constructor <;> linarith
            calc |(z - x t) i| * |p₀ i| ≤ 1 * |p₀ i| := by gcongr
              _ = |p₀ i| := one_mul _
      linarith [neg_abs_le ((z - x t) ⬝ᵥ p₀)]
    have e : S t = (choice Q (q t • P.β + p₀) ⬝ᵥ (q t • P.β + p₀) -
        Q (choice Q (q t • P.β + p₀))) - (x t ⬝ᵥ (q t • P.β + p₀) - Q (x t)) := rfl
    have e2 : z ⬝ᵥ (q t • P.β + p₀) - x t ⬝ᵥ (q t • P.β + p₀) =
        q t * (P.β ⬝ᵥ z - B t) + (z - x t) ⬝ᵥ p₀ := by
      simp only [B, dotProduct_add, dotProduct_smul, smul_eq_mul, sub_dotProduct]
      rw [dotProduct_comm z P.β, dotProduct_comm (x t) P.β]
      ring
    rw [e]
    linarith
  obtain ⟨i₀, hi₀⟩ := h.hlo
  obtain ⟨j₀, hj₀⟩ := h.hhi
  obtain ⟨zp, hzp, hzpb⟩ := exists_mem_simplexInterior_lt_dotProduct P.β hj₀
  obtain ⟨zm, hzm, hzmb⟩ := exists_mem_simplexInterior_lt_dotProduct (-P.β) (j := i₀)
    (b := -P.βbar) (by simp only [Pi.neg_apply]; linarith)
  rw [neg_dotProduct] at hzmb
  set dp := P.β ⬝ᵥ zp - P.βbar with hdp_def
  set dm := P.βbar - P.β ⬝ᵥ zm with hdm_def
  have hdp : 0 < dp := by simp only [dp]; linarith
  have hdm : 0 < dm := by simp only [dm]; linarith
  set Cp := Np + Q zp - mQ + 1 with hCp_def
  set Cm := Np + Q zm - mQ + 1 with hCm_def
  have hCp : 0 < Cp := by have := hmQ zp hzp; simp only [Cp]; linarith
  have hCm : 0 < Cm := by have := hmQ zm hzm; simp only [Cm]; linarith
  set dd := min dp dm with hdd
  have hdd0 : 0 < dd := lt_min hdp hdm
  have hev2 : ∀ᶠ t in atTop, 1 ≤ t ∧ S t ≤ 1 ∧ |ε₁ t| ≤ P.υ ^ 2 * dd / 4 := by
    have h1 := hS_lim.eventually (eventually_le_nhds one_pos)
    have h2 := hε₁.abs.eventually (eventually_le_nhds (show |(0 : ℝ)| < P.υ ^ 2 * dd / 4 by
      rw [abs_zero]; positivity))
    filter_upwards [eventually_ge_atTop 1, h1, h2] with t ht h1 h2
    exact ⟨ht, h1, h2⟩
  obtain ⟨T, hT⟩ := eventually_atTop.1 hev2
  set Qp := 2 * Cp / dp with hQp_def
  have hQp : 0 < Qp := by positivity
  have hq_up : ∀ᶠ t in atTop, q t ≤ Qp := by
    refine eventually_le_of_deriv_le (f := q)
      (f' := fun t => P.κ * (P.υ ^ 2 * (P.βbar - B t) + ε₁ t)) (t₀ := T) (L := Qp)
      (c := P.κ * (P.υ ^ 2 * dp / 4)) (by positivity)
      (fun t ht => hqd t (by linarith [(hT t ht.le).1])) ?_
    intro t ht hqt
    obtain ⟨h1t, -, hεt⟩ := hT t ht.le
    have hq0 : 0 < q t := lt_of_lt_of_le hQp hqt
    have hSl := hSlow zp hzp t (by linarith)
    have hA : q t * (P.β ⬝ᵥ zp - B t) ≤ Cp := by
      have := (hT t ht.le).2.1
      simp only [Cp]; linarith
    have hB' : P.β ⬝ᵥ zp - B t ≤ dp / 2 := by
      by_contra hcon
      push Not at hcon
      have h1 : q t * (dp / 2) < q t * (P.β ⬝ᵥ zp - B t) := mul_lt_mul_of_pos_left hcon hq0
      have h2 : Qp * (dp / 2) ≤ q t * (dp / 2) := mul_le_mul_of_nonneg_right hqt (by positivity)
      have e : Qp * (dp / 2) = Cp := by simp only [Qp]; field_simp
      linarith
    have h3 : P.βbar - B t ≤ -(dp / 2) := by simp only [dp] at hB' ⊢; linarith
    have h4 : ε₁ t ≤ P.υ ^ 2 * dp / 4 :=
      (le_abs_self _).trans (hεt.trans (by gcongr; exact min_le_left _ _))
    have h5 : P.υ ^ 2 * (P.βbar - B t) ≤ P.υ ^ 2 * (-(dp / 2)) :=
      mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
    have h6 : P.υ ^ 2 * (P.βbar - B t) + ε₁ t ≤ -(P.υ ^ 2 * dp / 4) := by linarith
    calc P.κ * (P.υ ^ 2 * (P.βbar - B t) + ε₁ t) ≤ P.κ * (-(P.υ ^ 2 * dp / 4)) :=
          mul_le_mul_of_nonneg_left h6 hκ.le
      _ = -(P.κ * (P.υ ^ 2 * dp / 4)) := by ring
  set Qm := 2 * Cm / dm with hQm_def
  have hQm : 0 < Qm := by positivity
  have hq_lo : ∀ᶠ t in atTop, -Qm ≤ q t := by
    refine eventually_ge_of_deriv_ge (f := q)
      (f' := fun t => P.κ * (P.υ ^ 2 * (P.βbar - B t) + ε₁ t)) (t₀ := T) (L := -Qm)
      (c := P.κ * (P.υ ^ 2 * dm / 4)) (by positivity)
      (fun t ht => hqd t (by linarith [(hT t ht.le).1])) ?_
    intro t ht hqt
    obtain ⟨h1t, -, hεt⟩ := hT t ht.le
    have hq0 : q t < 0 := lt_of_le_of_lt hqt (by linarith)
    have hSl := hSlow zm hzm t (by linarith)
    have hA : q t * (P.β ⬝ᵥ zm - B t) ≤ Cm := by
      have := (hT t ht.le).2.1
      simp only [Cm]; linarith
    have hB' : B t - P.β ⬝ᵥ zm ≤ dm / 2 := by
      by_contra hcon
      push Not at hcon
      have h1 : (-q t) * (dm / 2) < (-q t) * (B t - P.β ⬝ᵥ zm) :=
        mul_lt_mul_of_pos_left hcon (by linarith)
      have h2 : Qm * (dm / 2) ≤ (-q t) * (dm / 2) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have e : Qm * (dm / 2) = Cm := by simp only [Qm]; field_simp
      have e2 : (-q t) * (B t - P.β ⬝ᵥ zm) = q t * (P.β ⬝ᵥ zm - B t) := by ring
      linarith
    have h3 : dm / 2 ≤ P.βbar - B t := by simp only [dm] at hB' ⊢; linarith
    have h4 : -(P.υ ^ 2 * dm / 4) ≤ ε₁ t := by
      have h7 : |ε₁ t| ≤ P.υ ^ 2 * dm / 4 := hεt.trans (by gcongr; exact min_le_right _ _)
      linarith [neg_abs_le (ε₁ t)]
    have h5 : P.υ ^ 2 * (dm / 2) ≤ P.υ ^ 2 * (P.βbar - B t) :=
      mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
    have h6 : P.υ ^ 2 * dm / 4 ≤ P.υ ^ 2 * (P.βbar - B t) + ε₁ t := by linarith
    exact mul_le_mul_of_nonneg_left h6 hκ.le
  set Qb := max Qp Qm with hQb
  set P₁ := Qb * ‖P.β‖ + ‖p₀‖ with hP₁
  have hp_ev : ∀ᶠ t in atTop, ‖q t • P.β + p₀‖ ≤ P₁ := by
    filter_upwards [hq_up, hq_lo] with t h1 h2
    have hq : |q t| ≤ Qb := by
      rw [abs_le]; constructor
      · linarith [le_max_right Qp Qm]
      · linarith [le_max_left Qp Qm]
    calc ‖q t • P.β + p₀‖ ≤ ‖q t • P.β‖ + ‖p₀‖ := norm_add_le _ _
      _ = |q t| * ‖P.β‖ + ‖p₀‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ Qb * ‖P.β‖ + ‖p₀‖ := by gcongr
  obtain ⟨εy, hεy, hyε⟩ := exists_le_choice h.hQ P₁
  have hy_ev : ∀ᶠ t in atTop, ∀ i, εy ≤ y t i := hp_ev.mono fun t ht i => hyε _ ht i
  obtain ⟨T₂, hT₂⟩ := eventually_atTop.1 hy_ev
  have hx_ev : ∀ᶠ t in atTop, ∀ i, εy / 2 ≤ x t i := by
    rw [eventually_all]
    intro i
    refine eventually_ge_of_deriv_ge (f := fun t => x t i) (f' := fun t => y t i - x t i)
      (t₀ := max T₂ 0) (L := εy / 2) (c := εy / 2) (half_pos hεy) (fun t ht => ?_)
      (fun t ht hxt => ?_)
    · have ht0 : 0 < t := lt_of_le_of_lt (le_max_right _ _) ht
      have := hasDerivAt_pi.1 ((h.x_deriv ht0.le).hasDerivAt (Ici_mem_nhds ht0)) i
      simpa using this
    · have := hT₂ t (le_of_lt (lt_of_le_of_lt (le_max_left _ _) ht)) i
      linarith
  have hxy : Tendsto (fun t => x t - y t) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro η hη
    obtain ⟨δ, hδ, hδS⟩ := exists_le_storage h.hQ (half_pos hεy) P₁ hη
    have hSev := hS_lim.eventually (eventually_lt_nhds hδ)
    obtain ⟨T₃, hT₃⟩ := eventually_atTop.1 (((hSev.and hx_ev).and hp_ev).and
      (eventually_gt_atTop 0))
    refine ⟨T₃, fun t ht => ?_⟩
    obtain ⟨⟨⟨hSt, hxt⟩, hpt⟩, ht0⟩ := hT₃ t ht
    rw [dist_zero_right]
    by_contra hcon
    push Not at hcon
    have := hδS (x t) (h.x_mem ht0) hxt _ hpt hcon
    change storage Q (x t) (q t • P.β + p₀) < δ at hSt
    linarith
  have hφB : Tendsto (fun t => φ (q t) - B t) atTop (𝓝 0) := by
    have hc : Continuous fun v : Fin n → ℝ => P.β ⬝ᵥ v := continuous_const.dotProduct continuous_id
    have h1 := (hc.tendsto 0).comp hxy
    rw [dotProduct_zero] at h1
    have h2 := h1.neg
    rw [neg_zero] at h2
    refine h2.congr fun t => ?_
    simp only [Function.comp_apply, φ, B, y, dotProduct_sub]
    ring
  have hε₂ : Tendsto (fun t => ε₁ t + P.υ ^ 2 * (φ (q t) - B t)) atTop (𝓝 0) := by
    have := hε₁.add (hφB.const_mul (P.υ ^ 2)); rwa [mul_zero, add_zero] at this
  have hqd' : ∀ t, 0 < t → HasDerivAt q
      (P.κ * (P.υ ^ 2 * (P.βbar - φ (q t)) + (ε₁ t + P.υ ^ 2 * (φ (q t) - B t)))) t := by
    intro t ht
    refine (hqd t ht).congr_deriv ?_
    simp only [B]; ring
  have hq_lim : Tendsto q atTop (𝓝 qbar) := by
    rw [tendsto_order]
    constructor
    · intro a ha
      set L := (a + qbar) / 2 with hL
      have hL1 : a < L := by simp only [L]; linarith
      have hL2 : L < qbar := by simp only [L]; linarith
      have hmL : φ L < P.βbar := by rw [← hqbar]; exact hφmono hL2
      set mL := P.βbar - φ L with hmL_def
      have hmL0 : 0 < mL := by simp only [mL]; linarith
      obtain ⟨T₄, hT₄⟩ := eventually_atTop.1 (hε₂.abs.eventually (eventually_le_nhds
        (show |(0 : ℝ)| < P.υ ^ 2 * mL / 2 by rw [abs_zero]; positivity)))
      have hev := eventually_ge_of_deriv_ge (f := q)
        (f' := fun t => P.κ * (P.υ ^ 2 * (P.βbar - φ (q t)) +
          (ε₁ t + P.υ ^ 2 * (φ (q t) - B t))))
        (t₀ := max T₄ 0) (L := L) (c := P.κ * (P.υ ^ 2 * mL / 2)) (by positivity)
        (fun t ht => hqd' t (lt_of_le_of_lt (le_max_right _ _) ht))
        (fun t ht hqt => by
          have h1 := hT₄ t (le_of_lt (lt_of_le_of_lt (le_max_left _ _) ht))
          have h2 : φ (q t) ≤ φ L := hφmono.monotone hqt
          have h3 : P.υ ^ 2 * mL ≤ P.υ ^ 2 * (P.βbar - φ (q t)) :=
            mul_le_mul_of_nonneg_left (by simp only [mL]; linarith) (sq_nonneg _)
          have h4 := neg_abs_le (ε₁ t + P.υ ^ 2 * (φ (q t) - B t))
          apply mul_le_mul_of_nonneg_left _ hκ.le
          linarith)
      filter_upwards [hev] with t ht
      linarith
    · intro b hb
      set L := (b + qbar) / 2 with hL
      have hL1 : L < b := by simp only [L]; linarith
      have hL2 : qbar < L := by simp only [L]; linarith
      have hmL : P.βbar < φ L := by rw [← hqbar]; exact hφmono hL2
      set mL := φ L - P.βbar with hmL_def
      have hmL0 : 0 < mL := by simp only [mL]; linarith
      obtain ⟨T₄, hT₄⟩ := eventually_atTop.1 (hε₂.abs.eventually (eventually_le_nhds
        (show |(0 : ℝ)| < P.υ ^ 2 * mL / 2 by rw [abs_zero]; positivity)))
      have hev := eventually_le_of_deriv_le (f := q)
        (f' := fun t => P.κ * (P.υ ^ 2 * (P.βbar - φ (q t)) +
          (ε₁ t + P.υ ^ 2 * (φ (q t) - B t))))
        (t₀ := max T₄ 0) (L := L) (c := P.κ * (P.υ ^ 2 * mL / 2)) (by positivity)
        (fun t ht => hqd' t (lt_of_le_of_lt (le_max_right _ _) ht))
        (fun t ht hqt => by
          have h1 := hT₄ t (le_of_lt (lt_of_le_of_lt (le_max_left _ _) ht))
          have h2 : φ L ≤ φ (q t) := hφmono.monotone hqt
          have h3 : P.υ ^ 2 * (P.βbar - φ (q t)) ≤ P.υ ^ 2 * (-mL) :=
            mul_le_mul_of_nonneg_left (by simp only [mL]; linarith) (sq_nonneg _)
          have h4 := le_abs_self (ε₁ t + P.υ ^ 2 * (φ (q t) - B t))
          have h5 : P.υ ^ 2 * (P.βbar - φ (q t)) + (ε₁ t + P.υ ^ 2 * (φ (q t) - B t)) ≤
              -(P.υ ^ 2 * mL / 2) := by linarith
          calc P.κ * (P.υ ^ 2 * (P.βbar - φ (q t)) + (ε₁ t + P.υ ^ 2 * (φ (q t) - B t)))
              ≤ P.κ * (-(P.υ ^ 2 * mL / 2)) := mul_le_mul_of_nonneg_left h5 hκ.le
            _ = -(P.κ * (P.υ ^ 2 * mL / 2)) := by ring)
      filter_upwards [hev] with t ht
      linarith
  have hφq : Tendsto (fun t => φ (q t)) atTop (𝓝 P.βbar) := by
    rw [← hqbar]; exact (hφc.tendsto qbar).comp hq_lim
  have hB_lim : Tendsto B atTop (𝓝 P.βbar) := by
    have := hφq.sub hφB
    rw [sub_zero] at this
    exact this.congr fun t => by ring
  have hβbar0 : P.βbar ≠ 0 := by linarith [h.hβ i₀]
  have hI_lim : Tendsto I atTop (𝓝 (P.η * (1 - P.σ / P.βbar))) := by
    have hc : ContinuousAt (fun b : ℝ => P.η * (1 - P.σ / b)) P.βbar :=
      continuousAt_const.mul
        (continuousAt_const.sub (continuousAt_const.div continuousAt_id hβbar0))
    have h1 : Tendsto (fun t => P.Ihat (B t)) atTop (𝓝 (P.η * (1 - P.σ / P.βbar))) :=
      hc.tendsto.comp hB_lim
    have := hIl.add h1
    rw [zero_add] at this
    exact this.congr fun t => by simp only [B]; ring
  have hR_lim : Tendsto R atTop (𝓝 ((1 - P.η) * (1 - P.σ / P.βbar))) := by
    have hc : ContinuousAt (fun b : ℝ => (1 - P.η) * (1 - P.σ / b)) P.βbar :=
      continuousAt_const.mul
        (continuousAt_const.sub (continuousAt_const.div continuousAt_id hβbar0))
    have h1 : Tendsto (fun t => P.Rhat (B t)) atTop (𝓝 ((1 - P.η) * (1 - P.σ / P.βbar))) :=
      hc.tendsto.comp hB_lim
    have := hRl.add h1
    rw [zero_add] at this
    exact this.congr fun t => by simp only [B]; ring
  have hx_lim : Tendsto x atTop (𝓝 (choice Q (qbar • P.β + p₀))) := by
    have h1 : Tendsto y atTop (𝓝 (choice Q (qbar • P.β + p₀))) :=
      ((continuous_choice h.hQ).tendsto _).comp
        (((show Continuous fun q' : ℝ => q' • P.β + p₀ by fun_prop).tendsto qbar).comp hq_lim)
    have := hxy.add h1
    rw [zero_add] at this
    exact this.congr fun t => by simp
  refine ⟨qbar, fun q' => ⟨fun hq' => hφmono.injective (hq'.trans hqbar.symm),
    fun hq' => hq' ▸ hqbar⟩, hq_lim, hB_lim, hI_lim, hR_lim, hx_lim⟩

-- The global convergence of the closed loop under the standing hypotheses.
private theorem tendsto_all :
    ∃ qbar : ℝ, (∀ q' : ℝ, P.β ⬝ᵥ choice Q (q' • P.β + P.payoffBase) = P.βbar ↔ q' = qbar) ∧
      Tendsto q atTop (𝓝 qbar) ∧ Tendsto (fun t => P.β ⬝ᵥ x t) atTop (𝓝 P.βbar) ∧
      Tendsto I atTop (𝓝 (P.η * (1 - P.σ / P.βbar))) ∧
      Tendsto R atTop (𝓝 ((1 - P.η) * (1 - P.σ / P.βbar))) ∧
      Tendsto x atTop (𝓝 (choice Q (qbar • P.β + P.payoffBase))) := by
  obtain ⟨hS, ⟨ε₁, hε₁, hqd⟩, hIl, hRl⟩ := h.stage1
  exact h.stage2 hS hε₁ hqd hIl hRl

end Standing

end Convergence

end Domains.Biology.Epidemiology.EpidemicPopulationGamePBR

@[expose] public section

open Set Filter Real
open scoped Topology

namespace Domains.Biology.Epidemiology.EpidemicPopulationGamePBR

open MathlibExt.GameTheory.PerturbedBestResponse
open MathlibExt.Biology.Epidemiology.SEIRVital
open MathlibExt.Analysis.ODE.BarrierDissipation

variable {n : ℕ} [NeZero n]

/-- **Global convergence of the SIRS epidemic population game under perturbed best responses.** Let
`C = choice Q` be the choice function of an admissible perturbation `Q`, and let the parameters
satisfy `β⃗ᵢ > 0` for all `i`, `γ > 0`, `ω > 0`, `κ > 0`, `υ > 0` and `β⃗ᵢ < β̄ < β⃗ⱼ` for some
strategies `i` and `j`. For every solution of the closed loop (`IsSolution`) with `I(0) > 0`,
`x(0)` in the simplex and `𝓑(t) ≥ 𝓑_min` for all `t ≥ 0`, for some `𝓑_min > σ`, the equation
`β⃗ ⬝ᵥ C(q̄ β⃗ + p₀) = β̄` has a unique solution `q̄`, and `q(t) → q̄`, `𝓑(t) → β̄`,
`I(t) → η (1 - σ / β̄)`, `R(t) → (1 - η) (1 - σ / β̄)` and `x(t) → C(q̄ β⃗ + p₀)`, where
`p₀ = r̄ - c̃(Ī)`. This is item 1 of
`Domains.Biology.Epidemiology.EpidemicPopulationGamePBR.convergence_and_local_rate`.

Source: S. Park, J. Certório, N. C. Martins and R. J. La, *Epidemic population games and perturbed
best response dynamics*, IEEE Trans. Automat. Control 70 (2025); arXiv:2401.15475, Theorem 1, with
the proof in Appendix B. The source takes `β⃗₁ < ⋯ < β⃗ₙ` and `c₁ > ⋯ > cₙ` (Section I-C), `r̄ ≥ 0`
(Section III), `σ < 𝓑_min < β̄ < β⃗ₙ` (Theorem 1), and initial states with `I(0) ∈ (0, 1]` and
`R(0) ∈ [0, 1 - I(0)]` (Section I-C). Not stated in the cited source: the condition `β⃗ᵢ < β̄` for
some `i`, without which `q̄` need not exist; the explicit sign conditions `γ > 0` and `ω > 0`; the
reading of steepness with the gradient along the simplex; and dropping the orderings, the continuity
of `c`, `r̄ ≥ 0`, the bound `𝓑_min < β̄`, `I(0) ≤ 1` and the conditions on `R(0)`. -/
theorem tendsto_of_isSolution {P : Parameters n} {Q : (Fin n → ℝ) → ℝ}
    (hQ : IsAdmissiblePerturbation Q) (hβ : ∀ i, 0 < P.β i) (hγ : 0 < P.γ) (hω : 0 < P.ω)
    (hκ : 0 < P.κ) (hυ : 0 < P.υ) (hlo : ∃ i, P.β i < P.βbar) (hhi : ∃ j, P.βbar < P.β j)
    {I R q : ℝ → ℝ} {x : ℝ → Fin n → ℝ} (hsol : IsSolution P Q I R q x) (hI0 : 0 < I 0)
    (hx0 : ((∀ i, 0 ≤ x 0 i) ∧ ∑ i, x 0 i = 1)) {Bmin : ℝ} (hσB : P.σ < Bmin)
    (hB : ∀ t, 0 ≤ t → Bmin ≤ P.β ⬝ᵥ x t) :
    ∃ qbar : ℝ, (∀ q' : ℝ, P.β ⬝ᵥ choice Q (q' • P.β + P.payoffBase) = P.βbar ↔ q' = qbar) ∧
      Tendsto q atTop (𝓝 qbar) ∧ Tendsto (fun t => P.β ⬝ᵥ x t) atTop (𝓝 P.βbar) ∧
      Tendsto I atTop (𝓝 (P.η * (1 - P.σ / P.βbar))) ∧
      Tendsto R atTop (𝓝 ((1 - P.η) * (1 - P.σ / P.βbar))) ∧
      Tendsto x atTop (𝓝 (choice Q (qbar • P.β + P.payoffBase))) :=
  Standing.tendsto_all ⟨hQ, hβ, hγ, hω, hκ, hυ, hlo, hhi, hσB, hsol, hI0, hx0, hB⟩

end Domains.Biology.Epidemiology.EpidemicPopulationGamePBR
