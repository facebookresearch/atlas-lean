/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.Process.Stopping
public import MathlibExt.Probability.ItoIntegral

/-!
# Itô-log criterion for almost-sure extinction in a stochastic SIR model

C. Ji and D. Jiang, *The extinction and persistence of a stochastic SIR model*, Advances in
Difference Equations 2017 (2017), 30, study the SIR model with recruitment `Λ`, natural death
rate `μ`, transmission rate `β`, recovery rate `γ` and disease-induced death rate `δ` (the
source's `ϵ`), each class perturbed by its own multiplicative white noise:
`dS = (Λ - μ S - β S I) dt + ν₁ S dW₁`, `dI = (β S I - (μ + γ + δ) I) dt + ν₂ I dW₂`,
`dR = (γ I - μ R) dt + ν₃ R dW₃`, with independent Brownian motions `W₁, W₂, W₃` (system
(1.2)). Here the state is indexed by `Fin 3` (`0` for `S`, `1` for `I`, `2` for `R`), and so are
the noise intensities `ν` and the Brownian motions `W`.

The stochastic integrals are the repository's `L²` Itô integral `ProbabilityTheory.itoIntegral`,
so solutions (`IsSolution`) are continuous adapted processes with `E ∫_0^t X_j(s)² ds < ∞`.

This file states:
* `exists_isSolution_and_pos`: for positive parameters and positive initial values a solution
  exists, and every solution stays positive;
* `extinction`: Theorem 2.1 of the source, `limsup_{t → ∞} t⁻¹ log I(t) ≤ (μ + γ + δ + ν₂²/2)
  (R̃₀ - 1) < 0` almost surely when `μ > (ν₁² ∨ ν₂² ∨ ν₃²)/2` and the noise-adjusted
  reproduction number `R̃₀` (`noiseReproductionNumber`) is below `1`;
* `continuousLocalMartingale_strongLaw`: the strong law of large numbers for continuous local
  martingales, which the source's Lemma 2.2 rests on.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.StochasticSIRItoLogExtinctionWanted

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

/-- The state `(S, I, R)` of susceptible, infected and recovered individuals, indexed by
`Fin 3`. -/
abbrev State := Fin 3 → ℝ

/-- The drift of the SIR model with recruitment `Λ`, natural death rate `μ`, transmission rate
`β`, recovery rate `γ` and disease-induced death rate `δ`: at `x = (S, I, R)` it is
`(Λ - μ S - β S I, β S I - (μ + γ + δ) I, γ I - μ R)`.

Source: C. Ji and D. Jiang, *The extinction and persistence of a stochastic SIR model*, Advances
in Difference Equations 2017 (2017), 30, system (1.2). -/
def drift (Λ μ β γ δ : ℝ) (x : State) : State :=
  ![Λ - μ * x 0 - β * x 0 * x 1, β * x 0 * x 1 - (μ + γ + δ) * x 1, γ * x 1 - μ * x 2]

/-- **Solution of the stochastic SIR model with a noise on each class.** For a probability
space with filtration `F`, real processes `W j` (`j : Fin 3`), parameters `Λ μ β γ δ`, noise
intensities `ν j` and an initial state `x₀`, a process `X : ℝ≥0 → Ω → State` is a solution of
`dX_j = b_j(X) dt + ν_j X_j dW_j` (`b = drift Λ μ β γ δ`) when it is adapted to `F`, all its
paths are continuous, each coordinate satisfies `E ∫_0^t X_j(u)² du < ∞` for every `t`, and for
every coordinate `j` and every `t`, almost surely
`X_j(t) = x₀ j + ∫_0^t b_j(X(u)) du + ∫_0^t ν_j X_j(u) dW_j(u)`, the last integral being the
repository's `L²` Itô integral `itoIntegral`.

Source: C. Ji and D. Jiang, *The extinction and persistence of a stochastic SIR model*, Advances
in Difference Equations 2017 (2017), 30, system (1.2). -/
def IsSolution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (F : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (W : Fin 3 → ℝ≥0 → Ω → ℝ)
    (Λ μ β γ δ : ℝ) (ν : Fin 3 → ℝ) (x₀ : State) (X : ℝ≥0 → Ω → State) : Prop :=
  Adapted F X ∧ (∀ ω, Continuous fun t ↦ X t ω) ∧
    (∀ (j : Fin 3) (t : ℝ≥0),
      ∫⁻ ω, (∫⁻ u in Set.Ioc (0 : ℝ) t, ‖X u.toNNReal ω j‖ₑ ^ 2) ∂P ≠ ∞) ∧
    ∀ (j : Fin 3) (t : ℝ≥0), ∀ᵐ ω ∂P,
      X t ω j = x₀ j + (∫ u in (0 : ℝ)..t, drift Λ μ β γ δ (X u.toNNReal ω) j) +
        itoIntegral P F (W j) (fun u ω ↦ ν j * X u ω j) t ω

/-- The Brownian hypotheses on `W : Fin 3 → ℝ≥0 → Ω → ℝ`: each `W j` is a real Brownian motion
with continuous paths, adapted to `F`; the three processes are mutually independent; and for
`s ≤ t` the vector of increments `(W j t - W j s)_j` is independent of `F s`. -/
def IsBrownianTriple {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (F : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (W : Fin 3 → ℝ≥0 → Ω → ℝ) : Prop :=
  (∀ j, IsBrownianReal (W j) P) ∧ (∀ j ω, Continuous fun t ↦ W j t ω) ∧
    (∀ j, Adapted F (W j)) ∧ iIndepFun (fun j ω ↦ fun t ↦ W j t ω) P ∧
    ∀ s t : ℝ≥0, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω j ↦ W j t ω - W j s ω) inferInstance) (F s) P

/-- The noise-adjusted reproduction number
`R̃₀ = β Λ / (μ (μ + γ + δ + ν₂² / 2))` of the stochastic SIR model, where `ν₂ = ν 1` is the
noise intensity on the infected class.

Source: C. Ji and D. Jiang, *The extinction and persistence of a stochastic SIR model*, Advances
in Difference Equations 2017 (2017), 30, Section 2, the definition of `R̃₀` before
Theorem 2.1. -/
noncomputable def noiseReproductionNumber (Λ μ β γ δ : ℝ) (ν : Fin 3 → ℝ) : ℝ :=
  β * Λ / (μ * (μ + γ + δ + ν 1 ^ 2 / 2))

/-- **Global positive solutions of the stochastic SIR model.** Let `W` satisfy the Brownian
hypotheses `IsBrownianTriple` for a filtration `F` of a probability space, and let the parameters
$\Lambda, \mu, \beta, \gamma, \delta$ and the noise intensities $\nu_1, \nu_2, \nu_3$ (`ν 0`,
`ν 1`, `ν 2`) be positive. For every initial state $x_0 \in \mathbb{R}^3_{>0}$, the system

$$dS = (\Lambda - \mu S - \beta S I)\,dt + \nu_1 S\,dW_1, \quad
dI = (\beta S I - (\mu + \gamma + \delta) I)\,dt + \nu_2 I\,dW_2, \quad
dR = (\gamma I - \mu R)\,dt + \nu_3 R\,dW_3$$

has a solution (`IsSolution`) on $[0, \infty)$, and every solution from $x_0$ almost surely has
all three coordinates positive at all times.

Source: C. Ji and D. Jiang, *The extinction and persistence of a stochastic SIR model*, Advances
in Difference Equations 2017 (2017), 30, Section 1, after system (1.2): the source states the
existence of a solution in $\mathbb{R}^3_+$ and cites its reference [11] for it. -/
public theorem_wanted exists_isSolution_and_pos {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Filtration ℝ≥0 ‹MeasurableSpace Ω›)
    (W : Fin 3 → ℝ≥0 → Ω → ℝ) (hW : IsBrownianTriple P F W)
    {Λ μ β γ δ : ℝ} {ν : Fin 3 → ℝ} (hΛ : 0 < Λ) (hμ : 0 < μ) (hβ : 0 < β) (hγ : 0 < γ)
    (hδ : 0 < δ) (hν : ∀ j, 0 < ν j) (x₀ : State) (hx₀ : ∀ j, 0 < x₀ j) :
    (∃ X, IsSolution P F W Λ μ β γ δ ν x₀ X) ∧
      ∀ X, IsSolution P F W Λ μ β γ δ ν x₀ X → ∀ᵐ ω ∂P, ∀ t j, 0 < X t ω j

/-- **Itô-log criterion for almost-sure extinction** (Ji and Jiang). Let `W` satisfy the Brownian
hypotheses `IsBrownianTriple` for a filtration `F` of a probability space, and let the parameters
$\Lambda, \mu, \beta, \gamma, \delta$ and the noise intensities $\nu_1, \nu_2, \nu_3$ (`ν 0`,
`ν 1`, `ν 2`) be positive. The noise-adjusted reproduction number
$\tilde R_0^s = \beta\Lambda / (\mu(\mu + \gamma + \delta + \nu_2^2/2))$
(`noiseReproductionNumber`) is smaller than the deterministic one,
$R_0 = \beta\Lambda / (\mu(\mu + \gamma + \delta))$. Assume
$\mu > \tfrac12 \max(\nu_1^2, \nu_2^2, \nu_3^2)$ and $\tilde R_0^s < 1$. Then for every
initial state $x_0 \in \mathbb{R}^3_{>0}$ and every solution `X` from $x_0$ (`IsSolution`),
almost surely the infected class $I = X_1$ satisfies

$$\limsup_{t \to \infty} \frac{\ln I(t)}{t} \le
\Bigl(\mu + \gamma + \delta + \frac{\nu_2^2}{2}\Bigr)(\tilde R_0^s - 1) < 0,$$

stated as: for every $\varepsilon > 0$, eventually $\ln I(t) / t \le
(\mu + \gamma + \delta + \nu_2^2/2)(\tilde R_0^s - 1) + \varepsilon$; in particular
$I(t) \to 0$.

Source: C. Ji and D. Jiang, *The extinction and persistence of a stochastic SIR model*, Advances
in Difference Equations 2017 (2017), 30, Section 2, the comparison of $\tilde R_0$ with $R_0$
and Theorem 2.1. -/
public theorem_wanted extinction {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Filtration ℝ≥0 ‹MeasurableSpace Ω›)
    (W : Fin 3 → ℝ≥0 → Ω → ℝ) (hW : IsBrownianTriple P F W)
    {Λ μ β γ δ : ℝ} {ν : Fin 3 → ℝ} (hΛ : 0 < Λ) (hμ : 0 < μ) (hβ : 0 < β) (hγ : 0 < γ)
    (hδ : 0 < δ) (hν : ∀ j, 0 < ν j) :
    noiseReproductionNumber Λ μ β γ δ ν < β * Λ / (μ * (μ + γ + δ)) ∧
      ((∀ j, ν j ^ 2 / 2 < μ) → noiseReproductionNumber Λ μ β γ δ ν < 1 →
        ∀ (x₀ : State), (∀ j, 0 < x₀ j) → ∀ X, IsSolution P F W Λ μ β γ δ ν x₀ X →
          (μ + γ + δ + ν 1 ^ 2 / 2) * (noiseReproductionNumber Λ μ β γ δ ν - 1) < 0 ∧
          ∀ᵐ ω ∂P, (∀ ε > 0, ∀ᶠ t : ℝ≥0 in atTop, Real.log (X t ω 1) / t ≤
              (μ + γ + δ + ν 1 ^ 2 / 2) * (noiseReproductionNumber Λ μ β γ δ ν - 1) + ε) ∧
            Tendsto (fun t ↦ X t ω 1) atTop (𝓝 0))

/-- A real process `M` is a **continuous local martingale** for the filtration `F` under `P`: it
is adapted, almost all of its paths are continuous, and there are stopping times `τ n`, almost
surely nondecreasing in `n` and eventually above every time, such that each stopped process
`M^{τ n}` is an `F`-martingale. -/
def IsContinuousLocalMartingale {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (F : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (M : ℝ≥0 → Ω → ℝ) : Prop :=
  Adapted F M ∧ (∀ᵐ ω ∂P, Continuous fun t ↦ M t ω) ∧
    ∃ τ : ℕ → Ω → WithTop ℝ≥0, (∀ n, IsStoppingTime F (τ n)) ∧
      (∀ᵐ ω ∂P, Monotone (fun n ↦ τ n ω) ∧ ∀ T : ℝ≥0, ∃ n, (T : WithTop ℝ≥0) ≤ τ n ω) ∧
      ∀ n, Martingale (stoppedProcess M (τ n)) F P

/-- `A` is the **quadratic variation** `⟨M, M⟩` of a continuous local martingale `M`: it is
adapted, almost surely continuous, nondecreasing and zero at time `0`, and `M² - A` is a
continuous local martingale. -/
def IsQuadraticVariation {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (F : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (M A : ℝ≥0 → Ω → ℝ) : Prop :=
  Adapted F A ∧
    (∀ᵐ ω ∂P, Continuous (fun t ↦ A t ω) ∧ Monotone (fun t ↦ A t ω) ∧ A 0 ω = 0) ∧
    IsContinuousLocalMartingale P F (fun t ω ↦ M t ω ^ 2 - A t ω)

/-- **Strong law of large numbers for continuous local martingales.** Let $M$ be a real
continuous local martingale (`IsContinuousLocalMartingale`) on a probability space with
$M_0 = 0$ almost surely, and let $\langle M, M\rangle$ be its quadratic variation
(`IsQuadraticVariation`). If $\langle M, M\rangle_t \to \infty$ almost surely, then
$M_t / \langle M, M\rangle_t \to 0$ almost surely. If almost surely
$\limsup_{t \to \infty} \langle M, M\rangle_t / t < \infty$, stated as an eventual bound
$\langle M, M\rangle_t / t \le C$ with a finite $C$ depending on the path, then $M_t / t \to 0$
almost surely.

Source: R. Sh. Liptser, *A strong law of large numbers for local martingales*, Stochastics 3
(1980), 217–228. Ji and Jiang (Advances in Difference Equations 2017 (2017), 30) take their
Lemmas 2.1–2.2, which this law yields for the stochastic integrals of the solution, from their
reference [12]; they do not state the law. -/
public theorem_wanted continuousLocalMartingale_strongLaw {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 ‹MeasurableSpace Ω›)
    (M A : ℝ≥0 → Ω → ℝ) (hM : IsContinuousLocalMartingale P F M) (hM₀ : ∀ᵐ ω ∂P, M 0 ω = 0)
    (hA : IsQuadraticVariation P F M A) :
    ((∀ᵐ ω ∂P, Tendsto (fun t ↦ A t ω) atTop atTop) →
        ∀ᵐ ω ∂P, Tendsto (fun t ↦ M t ω / A t ω) atTop (𝓝 0)) ∧
      ((∀ᵐ ω ∂P, ∃ C : ℝ, ∀ᶠ t : ℝ≥0 in atTop, A t ω / t ≤ C) →
        ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 ↦ M t ω / t) atTop (𝓝 0))

end WantedExt.Biology.Epidemiology.StochasticSIRItoLogExtinctionWanted
