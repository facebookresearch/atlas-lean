/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.SpecialFunctions.ExponentialIntegral.Ei
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Occupation measure of the transient birth–death process

The time-averaged Poisson law of constitutive transcription and its generating
function in terms of the exponential integral.
-/

@[expose] public section

namespace WantedExt.Biology.TransientBirthDeathOccupationWanted

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

/-- Mean molecule count at process time `t` for transcription rate `α` and efflux
rate `β`, starting from mean `y₀`: `y(t) = (y₀ - α/β) * exp(-β*t) + α/β`.
For `α, β > 0`, `y₀ ≥ 0` and `t ≥ 0` this is nonnegative; otherwise the
definition is a totalized formula. -/
noncomputable def meanTraj (α β y₀ t : ℝ) : ℝ :=
  (y₀ - α / β) * Real.exp (-β * t) + α / β

/-- Right-hand side of the chemical master equation at count `x` for a law
`p : ℕ → ℝ`: `α * (p(x-1) - p(x)) + β * ((x+1) * p(x+1) - x * p(x))`,
with `p(-1) = 0` via the `x = 0` branch. -/
noncomputable def masterRHS (α β : ℝ) (p : ℕ → ℝ) (x : ℕ) : ℝ :=
  α * ((if x = 0 then 0 else p (x - 1)) - p x) +
    β * ((((x + 1 : ℕ) : ℝ) * p (x + 1)) - (x : ℝ) * p x)

/-- Transient law: the Poisson mass at count `x` with mean `meanTraj α β y₀ t`,
via Mathlib's `ProbabilityTheory.poissonMeasure`. For `t ≥ 0` under the source
parameters this is `exp(-y(t)) * y(t)^x / x! `; for negative means
`Real.toNNReal` totalizes to `0`. -/
noncomputable def transientPMF (α β y₀ t : ℝ) (x : ℕ) : ℝ :=
  (ProbabilityTheory.poissonMeasure (Real.toNNReal (meanTraj α β y₀ t))).real {x}

/-- Transient probability generating function `G(z; t) = exp((z - 1) * y(t))`. -/
noncomputable def transientPGF (α β y₀ z t : ℝ) : ℝ :=
  Real.exp ((z - 1) * meanTraj α β y₀ t)

/-- Occupation generating function for the uniform sampling law on `[0, T]`:
`H(z) = T⁻¹ ∫₀ᵀ G(z; t) dt`. -/
noncomputable def occupationPGF (α β y₀ T z : ℝ) : ℝ :=
  (1 / T) * ∫ t in (0 : ℝ)..T, transientPGF α β y₀ z t ∂volume

/-- Occupation measure at count `x` for the uniform sampling law on `[0, T]`:
`P(x) = T⁻¹ ∫₀ᵀ P(x; t) dt`. -/
noncomputable def occupationPMF (α β y₀ T : ℝ) (x : ℕ) : ℝ :=
  (1 / T) * ∫ t in (0 : ℝ)..T, transientPMF α β y₀ t x ∂volume

/-- General occupation measure at count `x` for a sampling law `μ` on process
times: `P_μ(x) = ∫ P(x; t) dμ(t)`. For probability `μ` supported on `t ≥ 0`
this is the `f`-mixture of the transient Poisson laws. -/
noncomputable def mixturePMF (α β y₀ : ℝ) (μ : Measure ℝ) (x : ℕ) : ℝ :=
  ∫ t, transientPMF α β y₀ t x ∂μ

/-- General occupation generating function for a sampling law `μ`:
`H_μ(z) = ∫ G(z; t) dμ(t)`. -/
noncomputable def mixturePGF (α β y₀ : ℝ) (μ : Measure ℝ) (z : ℝ) : ℝ :=
  ∫ t, transientPGF α β y₀ z t ∂μ

/-- **Occupation measure of the transient birth–death process.**
For constitutive transcription `∅ →α X →β ∅` with `α > 0`, `β > 0`,
initial mean `y₀ ≥ 0` and horizon `T > 0`, let `y(t) = c * exp(-β*t) + α/β`
with `c = y₀ - α/β`, and `u = z - 1`. Then: the mean solves `y' = α - β*y`
with `y(0) = y₀`; the Poisson curve `Poisson(y(t))` satisfies the chemical
master equation at every count and time `t ≥ 0`, one-sidedly on `Set.Ici 0`;
it is the unique nonnegative summable solution with initial law `Poisson(y₀)`;
its generating function is `G(z; t) = exp(u * y(t))` with convergence to
`Poisson(α/β)` as `t → ∞`; the uniform time average has generating function
`H(z) = e^{u*α/β} / (β*T) * (Ei(u*c) - Ei(u*c*e^{-β*T}))` when `u*c ≠ 0`
and `H(z) = e^{u*α/β}` when `u*c = 0`, with `Ei` the
`MetaMathlibExt.realExponentialIntegral` (principal value for positive
arguments); for any probability sampling law on nonnegative times the mixture
of transient laws has generating function `E_f[G(z; t)]`, in particular the
uniform average satisfies `HasSum` with `H(z)`; and the time-averaged counts
converge to the stationary Poisson law as `T → ∞` (ergodic theorem).
The hypotheses `y₀ ≥ 0` and `T > 0` supply the source's implicit
nonnegativity of the Poisson mean and positivity of the sampling horizon;
nonnegativity, summability and one-sided differentiability supply the
uniqueness class, and the sampling law is supported on `t ≥ 0`.

Source: G. Gorin, M. Fang, T. Chari and L. Pachter, "RNA velocity unraveled",
PLoS Computational Biology 18 (2022), e1010492, section on stochastic models
and occupation measures, Eqs. (8)–(16),
https://doi.org/10.1371/journal.pcbi.1010492. -/
public theorem_wanted occupation_generating_function
    (α β y₀ T z : ℝ) (hα : 0 < α) (hβ : 0 < β) (hy₀ : 0 ≤ y₀) (hT : 0 < T) :
    (meanTraj α β y₀ 0 = y₀ ∧
      ∀ t : ℝ, HasDerivAt (meanTraj α β y₀) (α - β * meanTraj α β y₀ t) t) ∧
    (∀ x : ℕ, ∀ t : ℝ, 0 ≤ t →
      HasDerivWithinAt (fun t => transientPMF α β y₀ t x)
        (masterRHS α β (fun x => transientPMF α β y₀ t x) x) (Set.Ici 0) t) ∧
    (∀ p : ℝ → ℕ → ℝ,
      (∀ x : ℕ, p 0 x = (ProbabilityTheory.poissonMeasure (Real.toNNReal y₀)).real {x}) →
      (∀ t : ℝ, 0 ≤ t → ∀ x : ℕ, 0 ≤ p t x) →
      (∀ t : ℝ, 0 ≤ t → HasSum (p t) 1) →
      (∀ x : ℕ, ∀ t : ℝ, 0 ≤ t →
        HasDerivWithinAt (fun u => p u x) (masterRHS α β (p t) x) (Set.Ici 0) t) →
      ∀ t : ℝ, 0 ≤ t → ∀ x : ℕ, p t x = transientPMF α β y₀ t x) ∧
    (∀ t : ℝ, 0 ≤ t →
      HasSum (fun x : ℕ => transientPMF α β y₀ t x * z ^ x)
        (transientPGF α β y₀ z t)) ∧
    (∀ x : ℕ, Tendsto (fun t => transientPMF α β y₀ t x) atTop
      (nhds ((ProbabilityTheory.poissonMeasure
        (Real.toNNReal (α / β))).real {x}))) ∧
    (((z - 1) * (y₀ - α / β) ≠ 0 →
      occupationPGF α β y₀ T z =
        Real.exp ((z - 1) * (α / β)) / (β * T) *
          (MetaMathlibExt.realExponentialIntegral ((z - 1) * (y₀ - α / β)) -
            MetaMathlibExt.realExponentialIntegral
              ((z - 1) * (y₀ - α / β) * Real.exp (-β * T)))) ∧
      ((z - 1) * (y₀ - α / β) = 0 →
      occupationPGF α β y₀ T z = Real.exp ((z - 1) * (α / β)))) ∧
    (∀ μ : Measure ℝ, IsProbabilityMeasure μ → (∀ᵐ t ∂μ, 0 ≤ t) →
      HasSum (fun x : ℕ => mixturePMF α β y₀ μ x * z ^ x)
        (mixturePGF α β y₀ μ z)) ∧
    (HasSum (fun x : ℕ => occupationPMF α β y₀ T x * z ^ x)
      (occupationPGF α β y₀ T z)) ∧
    (∀ x : ℕ, Tendsto (fun T => occupationPMF α β y₀ T x) atTop
      (nhds ((ProbabilityTheory.poissonMeasure
        (Real.toNNReal (α / β))).real {x})))

end WantedExt.Biology.TransientBirthDeathOccupationWanted
