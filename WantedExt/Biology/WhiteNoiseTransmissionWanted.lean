/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.ItoIntegral
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Process.Stopping
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Local solution of a white-noise transmission model

The coordinates are susceptible, infected, recovered, and environmental virus quantities,
in that order. Both noisy transmission rates are driven by the same real Brownian motion.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace WantedExt.Biology.WhiteNoiseTransmissionWanted

/-- The state `(s, i, r, w)` in `ℝ⁴`. -/
abbrev State := Fin 4 → ℝ

/-- The drift of the SIR model with an environmental reservoir: at `x = (s, i, r, w)`,
with `q = (β₁ i + β₂ w) s`, it is
`(recruitment - q - d s, q - (d + d₁ + σ) i, σ i - d r, α i - η w)`. -/
def drift (recruitment β₁ β₂ d d₁ σ α η : ℝ) (x : State) : State :=
  let q := (β₁ * x 1 + β₂ * x 3) * x 0
  ![recruitment - q - d * x 0, q - (d + d₁ + σ) * x 1,
    σ * x 1 - d * x 2, α * x 1 - η * x 3]

/-- The diffusion vector for one shared real Brownian motion: at `x = (s, i, r, w)`,
with `h = η₁ s i + η₂ s w`, it is `(-h, h, 0, 0)`. -/
def diffusion (η₁ η₂ : ℝ) (x : State) : State :=
  let h := η₁ * x 0 * x 1 + η₂ * x 0 * x 3
  ![-h, h, 0, 0]

open Classical in
/-- A diffusion coordinate switched off after the finite stopping time `θ`. -/
noncomputable def stoppedDiffusion {Ω : Type*} (g : State → State)
    (X : ℝ≥0 → Ω → State) (θ : Ω → ℝ≥0) (j : Fin 4) (t : ℝ≥0) (ω : Ω) : ℝ :=
  if t ≤ θ ω then g (X t ω) j else 0

/-- `X` is a continuous strong local solution on `[0, τ)` of `dX = b(X) dt + g(X) dB`
with `X 0 = x₀`, specified by stopped Itô equations. `τ` is a stopping time and, almost surely,
`0 < τ`, `X 0 = x₀` and `X` is continuous on `[0, τ)`. There are finite stopping times `θ n`
that almost surely increase to `τ` and stay below it, such that each stopped process
`X^{θ n}` is progressive and almost surely continuous and, for every coordinate `j` and every
`t`, the stopped diffusion (`g (X u) j` for `u ≤ θ n`, `0` after) is square integrable and
Itô-approximable on `[0, t]`, `u ↦ b (X u) j` is almost surely interval integrable on
`[0, t ∧ θ n]`, and almost surely
`X (t ∧ θ n) j = x₀ j + ∫_0^{t ∧ θ n} b (X u) j du + ∫_0^t (stopped diffusion) dB`, the last
integral being the repository's `L²` Itô integral `itoIntegral`. Values of `X` at and after
`τ` have no role. -/
def IsLocalSolution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (F : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (B : ℝ≥0 → Ω → ℝ)
    (b g : State → State) (x₀ : State) (X : ℝ≥0 → Ω → State)
    (τ : Ω → WithTop ℝ≥0) : Prop :=
  IsStoppingTime F τ ∧
  (∀ᵐ ω ∂P, 0 < τ ω ∧ X 0 ω = x₀ ∧
    ContinuousOn (fun t ↦ X t ω) {t | (t : WithTop ℝ≥0) < τ ω}) ∧
  ∃ θ : ℕ → Ω → ℝ≥0,
    (∀ n, IsStoppingTime F (fun ω ↦ (θ n ω : WithTop ℝ≥0))) ∧
    (∀ᵐ ω ∂P, Monotone (fun n ↦ θ n ω) ∧
      (∀ n, (θ n ω : WithTop ℝ≥0) < τ ω) ∧
      Tendsto (fun n ↦ (θ n ω : WithTop ℝ≥0)) atTop (𝓝 (τ ω))) ∧
    ∀ n,
      IsProgressive F (stoppedProcess X (fun ω ↦ (θ n ω : WithTop ℝ≥0))) ∧
      (∀ᵐ ω ∂P, Continuous fun t ↦
        stoppedProcess X (fun ω ↦ (θ n ω : WithTop ℝ≥0)) t ω) ∧
      ∀ (j : Fin 4) (t : ℝ≥0),
        IsItoApproximable P F (stoppedDiffusion g X (θ n) j) t ∧
        (∫⁻ ω, (∫⁻ u in Set.Ioc (0 : ℝ) t,
          ‖stoppedDiffusion g X (θ n) j u.toNNReal ω‖ₑ ^ 2) ∂P ≠ ∞) ∧
        ∀ᵐ ω ∂P,
          IntervalIntegrable (fun u ↦ b (X u.toNNReal ω) j) volume
            0 (min t (θ n ω) : ℝ) ∧
          X (min t (θ n ω)) ω j = x₀ j +
            (∫ u in (0 : ℝ)..(min t (θ n ω) : ℝ), b (X u.toNNReal ω) j) +
            itoIntegral P F B (stoppedDiffusion g X (θ n) j) t ω

/-- A finite lifetime ends in explosion: the norm tends to infinity as time approaches it
from below. An infinite lifetime imposes no explosion condition. -/
def IsExplosionTime {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℝ≥0 → Ω → State) (τ : Ω → WithTop ℝ≥0) : Prop :=
  ∀ᵐ ω ∂P, ∀ T : ℝ≥0, τ ω = (T : WithTop ℝ≥0) →
    Tendsto (fun t ↦ ‖X t ω‖) (𝓝[<] T) atTop

/-- **Local solution of the white-noise transmission model.** The drift and diffusion are
locally Lipschitz. For every nonnegative initial state there is a continuous strong solution
on `[0, τₑ)`, where `τₑ > 0` is its maximal lifetime and a stopping time, possibly infinite.
At a finite `τₑ` its norm diverges. Every other local solution driven by the same Brownian
motion with the same initial state has lifetime at most `τₑ` and agrees almost surely at all
times in the common pre-explosion interval.

The parameters are finite real numbers and the noise intensities `η₁, η₂` are positive.
Local existence does not require sign restrictions on the other parameters. Here `ℝ⁴₊`
means coordinatewise nonnegative states, so strictly positive states are included.
Brownian adaptation and independence of increments from the filtration's past are explicit.
Square integrability is required only after localization, through `IsLocalSolution`.

Source: T. Khan, G. Zaman and Y. El-Khatib, "Modeling the dynamics of novel coronavirus
(COVID-19) via stochastic epidemic model", Results in Physics 24 (2021), 104004,
https://doi.org/10.1016/j.rinp.2021.104004, model (1) and the local-existence step at the start
of the proof of Theorem 2. The source assumes all parameters nonnegative and does not prove
the statement for parameters of other signs. -/
theorem_wanted whiteNoiseTransmission_existsUnique {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (B : ℝ≥0 → Ω → ℝ)
    (hB : IsBrownianReal B P) (hBF : Adapted F B)
    (hBindep : ∀ s t : ℝ≥0, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω ↦ B t ω - B s ω) inferInstance) (F s) P)
    (recruitment β₁ β₂ d d₁ σ α η η₁ η₂ : ℝ) (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) :
    LocallyLipschitz (drift recruitment β₁ β₂ d d₁ σ α η) ∧
    LocallyLipschitz (diffusion η₁ η₂) ∧
    ∀ x₀ : State, (∀ j : Fin 4, 0 ≤ x₀ j) →
      ∃ (X : ℝ≥0 → Ω → State) (τₑ : Ω → WithTop ℝ≥0),
        IsLocalSolution P F B (drift recruitment β₁ β₂ d d₁ σ α η)
          (diffusion η₁ η₂) x₀ X τₑ ∧
        IsExplosionTime P X τₑ ∧
        ∀ (Y : ℝ≥0 → Ω → State) (υ : Ω → WithTop ℝ≥0),
          IsLocalSolution P F B (drift recruitment β₁ β₂ d d₁ σ α η)
            (diffusion η₁ η₂) x₀ Y υ →
          ∀ᵐ ω ∂P, υ ω ≤ τₑ ω ∧
            ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < min (τₑ ω) (υ ω) → X t ω = Y t ω

end WantedExt.Biology.WhiteNoiseTransmissionWanted
