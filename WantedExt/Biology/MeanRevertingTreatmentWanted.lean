/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.ItoIntegral
public import Mathlib.Probability.Process.Stopping
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.Deriv.Basic

@[expose] public section

namespace WantedExt.Biology.MeanRevertingTreatmentWanted

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

/-- The treatment recovery rate `kbar + ouPathSolution κ σk (kinit - kbar) (fun u => B u ω) t`: the
pathwise Ornstein–Uhlenbeck process with mean-reversion rate `κ`, volatility `σk`, long-run mean
`kbar` and initial value `kinit`, driven by the path of `B`, that is
`kbar + e^{-κt} (kinit - kbar) + σk (B t ω - e^{-κt} B 0 ω - κ ∫_0^t e^{-κ(t-u)} B u ω du)`. -/
noncomputable def recoveryProcess {Ω : Type*} (κ σk kbar kinit : ℝ)
    (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  kbar + ouPathSolution κ σk (kinit - kbar) (fun u => B u.toNNReal ω) t

/-- The integrand `H` cut off after `τ`: `H t ω` when `t ≤ τ ω`, and `0` otherwise (that is,
`H_t 1_{t ≤ τ}`), for any `τ : Ω → ℝ≥0`. -/
noncomputable def stoppedIntegrand {Ω : Type*} (H : ℝ≥0 → Ω → ℝ)
    (τ : Ω → ℝ≥0) (t : ℝ≥0) (ω : Ω) : ℝ :=
  if t ≤ τ ω then H t ω else 0

/-- `J` is a continuous local Itô integral of `H` against `B` on `[0, T]`: `H` and `J` are
progressive for `F`; almost surely `t ↦ J t ω` is continuous on `[0, T]` and `J 0 ω = 0`; and there
are stopping times `τ n ≤ T`, nondecreasing in `n`, with `τ n ω = T` for all large `n` almost
surely, such that for every `n` and `t ≤ T` the cut-off integrand `stoppedIntegrand H (τ n)` is
Itô-approximable on `[0, t]` and
`J (min t (τ n ω)) ω = itoIntegral P F B (stoppedIntegrand H (τ n)) t ω` almost surely. -/
def IsLocalItoIntegral {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    (F : Filtration ℝ≥0 mΩ) (B H : ℝ≥0 → Ω → ℝ) (T : ℝ≥0)
    (J : ℝ≥0 → Ω → ℝ) : Prop :=
  IsProgressive F H ∧ IsProgressive F J ∧
    (∀ᵐ ω ∂P, ContinuousOn (fun t => J t ω) (Set.Iic T) ∧ J 0 ω = 0) ∧
    ∃ τ : ℕ → Ω → ℝ≥0,
      (∀ n, IsStoppingTime F (fun ω => (τ n ω : WithTop ℝ≥0))) ∧
      (∀ ω, Monotone (fun n => τ n ω) ∧ ∀ n, τ n ω ≤ T) ∧
      (∀ᵐ ω ∂P, ∃ n, ∀ m ≥ n, τ m ω = T) ∧
      (∀ n, ∀ t ≤ T, IsItoApproximable P F (stoppedIntegrand H (τ n)) t) ∧
      ∀ n, ∀ t ≤ T, ∀ᵐ ω ∂P,
        J (min t (τ n ω)) ω = itoIntegral P F B (stoppedIntegrand H (τ n)) t ω

/-- `Y` has the stochastic-exponential form of a solution of `dY = Y (b dt + v dB)` with `Y 0 = y₀`
on `[0, T]`: `Y` is progressive and there is a local Itô integral `J` of `v` against `B` on `[0, T]`
(`IsLocalItoIntegral P F B v T J`) such that, almost surely, `u ↦ b u ω - (v u ω)^2 / 2` is
integrable on `[0, T]`, `t ↦ Y t ω` is continuous on `[0, T]`, and for every `t ≤ T`, `0 < Y t ω`
and `Y t ω = y₀ exp(∫_0^t (b u ω - (v u ω)^2 / 2) du + J t ω)`. -/
def IsGeometricSolution {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    (F : Filtration ℝ≥0 mΩ) (B b v : ℝ≥0 → Ω → ℝ) (y₀ : ℝ) (T : ℝ≥0)
    (Y : ℝ≥0 → Ω → ℝ) : Prop :=
  IsProgressive F Y ∧
    ∃ J : ℝ≥0 → Ω → ℝ, IsLocalItoIntegral P F B v T J ∧
      ∀ᵐ ω ∂P,
        IntervalIntegrable
          (fun u : ℝ => b u.toNNReal ω - (v u.toNNReal ω) ^ 2 / 2) volume 0 T ∧
        ContinuousOn (fun t => Y t ω) (Set.Iic T) ∧
        ∀ t ≤ T, 0 < Y t ω ∧
          Y t ω = y₀ * Real.exp
            ((∫ u in (0 : ℝ)..t, b u.toNNReal ω - (v u.toNNReal ω) ^ 2 / 2) + J t ω)

/-- An admissible treatment allocation `α` with infected state `I` in the low-infection model: `α`
is progressive with `∫_0^T (α u ω σ)^2 du < ∞` almost surely (no bound is imposed on `α`); `I` has
the stochastic-exponential form of a solution of `dI = I ((r + α σ X) dt + α σ dB)` with `I 0 = i₀`
on `[0, T]` (`IsGeometricSolution P F B (r + α σ X) (α σ) i₀ T I`); and
`t ↦ I (min t T) / Z (min t T)` is an `F`-martingale under `P`. The terminal loss of `I` may be
infinite. -/
def IsAdmissible {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    (F : Filtration ℝ≥0 mΩ) (B X Z : ℝ≥0 → Ω → ℝ) (r σ i₀ : ℝ) (T : ℝ≥0)
    (α I : ℝ≥0 → Ω → ℝ) : Prop :=
  IsProgressive F α ∧
    (∀ᵐ ω ∂P, IntervalIntegrable
      (fun u : ℝ => (α u.toNNReal ω * σ) ^ 2) volume 0 T) ∧
    IsGeometricSolution P F B (fun t ω => r + α t ω * σ * X t ω)
      (fun t ω => α t ω * σ) i₀ T I ∧
    Martingale (fun t ω => I (min t T) ω / Z (min t T) ω) F P

/-- The terminal loss `∫ (I T ω)^(1-γ) / (1-γ) dP(ω)`, computed in `[0, ∞]` with negative values of
the integrand counted as `0`; it may be infinite. -/
noncomputable def terminalLoss {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (γ : ℝ) (T : ℝ≥0) (I : ℝ≥0 → Ω → ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal (Real.rpow (I T ω) (1 - γ) / (1 - γ)) ∂P

/-- `riccatiRate κ σx γ = κ - (1 - 1/γ) σx`. -/
noncomputable def riccatiRate (κ σx γ : ℝ) : ℝ :=
  κ - (1 - 1 / γ) * σx

/-- `√(riccatiRate κ σx γ ^ 2 - σx^2 / γ * (1/γ - 1))`, the nonnegative square root, taken to be `0`
when the radicand is negative. -/
noncomputable def riccatiRoot (κ σx γ : ℝ) : ℝ :=
  Real.sqrt ((riccatiRate κ σx γ) ^ 2 - σx ^ 2 / γ * (1 / γ - 1))

/-- `(ρ + δ) - (ρ - δ) e^{-2δτ}`, with `ρ = riccatiRate κ σx γ` and `δ = riccatiRoot κ σx γ`. -/
noncomputable def riccatiDenominator (κ σx γ τ : ℝ) : ℝ :=
  riccatiRate κ σx γ + riccatiRoot κ σx γ -
    (riccatiRate κ σx γ - riccatiRoot κ σx γ) * Real.exp (-2 * riccatiRoot κ σx γ * τ)

/-- The quadratic coefficient `(1/γ - 1) (1 - e^{-2δτ}) / ((ρ + δ) - (ρ - δ) e^{-2δτ})`, with
`ρ = riccatiRate κ σx γ` and `δ = riccatiRoot κ σx γ` (the value is `0` where the denominator
vanishes). -/
noncomputable def coefficient₁ (κ σx γ τ : ℝ) : ℝ :=
  (1 / γ - 1) * (1 - Real.exp (-2 * riccatiRoot κ σx γ * τ)) /
    riccatiDenominator κ σx γ τ

/-- The linear coefficient `∫_0^τ κ xbar A(s) exp(∫_s^τ (σx^2/γ A(u) - ρ) du) ds`, with
`A = coefficient₁ κ σx γ` and `ρ = riccatiRate κ σx γ`. -/
noncomputable def coefficient₂ (κ σx xbar γ τ : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..τ, κ * xbar * coefficient₁ κ σx γ s *
    Real.exp (∫ u in s..τ, σx ^ 2 / γ * coefficient₁ κ σx γ u - riccatiRate κ σx γ)

/-- The constant coefficient `∫_0^τ (σx^2/2 (A(s) + C(s)^2/γ) + κ xbar C(s) + (1 - γ) r) ds`, with
`A = coefficient₁ κ σx γ` and `C = coefficient₂ κ σx xbar γ`. -/
noncomputable def coefficient₃ (r κ σx xbar γ τ : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..τ,
    σx ^ 2 / 2 * (coefficient₁ κ σx γ s + (coefficient₂ κ σx xbar γ s) ^ 2 / γ) +
      κ * xbar * coefficient₂ κ σx xbar γ s + (1 - γ) * r

/-- The exponential-quadratic kernel `exp((A(τ) x^2/2 + C(τ) x + E(τ)) / γ)`, with
`A = coefficient₁ κ σx γ`, `C = coefficient₂ κ σx xbar γ` and `E = coefficient₃ r κ σx xbar γ`. -/
noncomputable def kernel (r κ σx xbar γ x τ : ℝ) : ℝ :=
  Real.exp ((coefficient₁ κ σx γ τ * x ^ 2 / 2 +
    coefficient₂ κ σx xbar γ τ * x + coefficient₃ r κ σx xbar γ τ) / γ)

/-- The allocation `X t ω / (γ σ) + σx / (|γ| σ) (A(T - t) X t ω + C(T - t))`, with
`A = coefficient₁ κ σx γ` and `C = coefficient₂ κ σx xbar γ`: a myopic term plus a mean-reversion
hedging term. -/
noncomputable def optimalAllocation {Ω : Type*} (X : ℝ≥0 → Ω → ℝ)
    (κ σ σx xbar γ : ℝ) (T t : ℝ≥0) (ω : Ω) : ℝ :=
  X t ω / (γ * σ) + σx / (|γ| * σ) *
    (coefficient₁ κ σx γ ((T : ℝ) - t) * X t ω +
      coefficient₂ κ σx xbar γ ((T : ℝ) - t))

/-- **Optimal treatment under mean-reverting uncertainty.** In the low-infection SIR approximation,
for `κ > 0`, `σ < 0`, `γ < 0`, and `σk/σ < 0`, there is a unique optimum, given by
`optimalAllocation`, and its state is `Z^(1/γ) H₀(X,T-t)`. The process `Z` solves
`dZ/Z = (r+X²) dt + X dB` with the stated initial normalization. The quadratic coefficient solves
the zero-initialized scalar Riccati equation for every nonnegative time; the remaining coefficients
are its deterministic integrals.

We spell out the standard stochastic-control conventions: a probability space with a usual
filtration, Brownian increments independent of the past, a finite nonnegative horizon, positive
deterministic initial infection, and progressively measurable, locally square-integrable real
controls satisfying the complete-market budget-martingale condition. This condition rules out loss
of budget through strict local martingales. Uniqueness means equality of controls almost everywhere
in time and probability, and indistinguishability of the continuous infected states on the horizon.
The extended loss includes competitors with infinite expected loss.

Source: N. M. Gatto and H. Schellhorn, "Optimal control of the SIR model in the presence of
transmission and treatment uncertainty", Mathematical Biosciences 333 (2021), 108539,
Eqs. (2)–(11), Definition (12)–(15), Proposition 1 and Eq. (20),
https://doi.org/10.1016/j.mbs.2021.108539; J. A. Wachter, "Portfolio and consumption decisions
under mean-reverting returns: an exact solution for complete markets", Journal of Financial
and Quantitative Analysis 37 (2002), 63–91. -/
public theorem_wanted optimal_treatment_allocation {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ)
    [F.IsComplete P] [F.IsRightContinuous] (B : ℝ≥0 → Ω → ℝ)
    (hB : IsBrownianReal B P) (hBF : Adapted F B)
    (hInd : ∀ s t : ℝ≥0, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (F s) P)
    (β K₀ μ₀ μ₁ kbar kinit κ σ σk γ i₀ : ℝ) (T : ℝ≥0)
    (hκ : 0 < κ) (hσ : σ < 0) (hγ : γ < 0) (hσx : σk / σ < 0) (hi₀ : 0 < i₀) :
    let r := β - K₀ - μ₀
    let σx := σk / σ
    let xbar := (K₀ + μ₀ - μ₁ - kbar) / σ
    let xinit := (K₀ + μ₀ - μ₁ - kinit) / σ
    let X := fun t ω => (K₀ + μ₀ - μ₁ - recoveryProcess κ σk kbar kinit B t ω) / σ
    let αstar := optimalAllocation X κ σ σx xbar γ T
    let z₀ := Real.rpow (i₀ / kernel r κ σx xbar γ xinit T) γ
    coefficient₁ κ σx γ 0 = 0 ∧
    (∀ τ : ℝ, 0 ≤ τ → 0 < riccatiDenominator κ σx γ τ) ∧
    (∀ τ : ℝ, 0 ≤ τ → HasDerivAt (coefficient₁ κ σx γ)
      (σx ^ 2 / γ * (coefficient₁ κ σx γ τ) ^ 2 -
        2 * riccatiRate κ σx γ * coefficient₁ κ σx γ τ + (1 / γ - 1)) τ) ∧
    ContinuousOn (coefficient₁ κ σx γ) (Set.Ici 0) ∧
    ContinuousOn (coefficient₂ κ σx xbar γ) (Set.Ici 0) ∧
    ContinuousOn (coefficient₃ r κ σx xbar γ) (Set.Ici 0) ∧
    coefficient₂ κ σx xbar γ 0 = 0 ∧ coefficient₃ r κ σx xbar γ 0 = 0 ∧
    ∃ Istar Z : ℝ≥0 → Ω → ℝ,
      IsGeometricSolution P F B (fun t ω => r + (X t ω) ^ 2) X z₀ T Z ∧
      IsAdmissible P F B X Z r σ i₀ T αstar Istar ∧
      (∀ᵐ ω ∂P, ∀ t ≤ T,
        Istar t ω = Real.rpow (Z t ω) (1 / γ) *
          kernel r κ σx xbar γ (X t ω) ((T : ℝ) - t)) ∧
      Integrable (fun ω => Real.rpow (Istar T ω) (1 - γ)) P ∧
      ∀ α I : ℝ≥0 → Ω → ℝ, IsAdmissible P F B X Z r σ i₀ T α I →
        terminalLoss P γ T Istar ≤ terminalLoss P γ T I ∧
        (terminalLoss P γ T I = terminalLoss P γ T Istar →
          (∀ᵐ ω ∂P, ∀ᵐ u ∂(volume.restrict (Set.Ioc (0 : ℝ) T)),
            α u.toNNReal ω = αstar u.toNNReal ω) ∧
          (∀ᵐ ω ∂P, ∀ t ≤ T, I t ω = Istar t ω))

end WantedExt.Biology.MeanRevertingTreatmentWanted
