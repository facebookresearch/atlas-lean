/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Set.Operations
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

namespace WantedExt.Biology.FossilizedBirthDeathWanted

open MeasureTheory

/-- Net diversification rate `d = λ - μ` of a birth–death process with
speciation rate `λ` and extinction rate `μ`. -/
noncomputable def netDiversification (lam mu : ℝ) : ℝ := lam - mu

/-- Turnover `ν = μ / λ`, the extinction rate relative to speciation. -/
noncomputable def turnover (lam mu : ℝ) : ℝ := mu / lam

/-- Fossil-sampling proportion `s = ψ / (μ + ψ)` for extinction rate `μ`
and fossil-sampling rate `ψ`. -/
noncomputable def fossilSamplingProp (mu psi : ℝ) : ℝ := psi / (mu + psi)

/-- Birth–death rate triples `(λ, μ, ψ)` with `λ > μ > 0` and `ψ ≥ 0`,
as `p.1 = λ`, `p.2.1 = μ`, `p.2.2 = ψ`. -/
def birthDeathDomain : Set (ℝ × ℝ × ℝ) :=
  {p | 0 < p.2.1 ∧ p.2.1 < p.1 ∧ 0 ≤ p.2.2}

/-- Diversification triples `(d, ν, s)` with `d > 0`, `0 < ν < 1` and
`0 ≤ s < 1`, as `q.1 = d`, `q.2.1 = ν`, `q.2.2 = s`. -/
def diversificationCodomain : Set (ℝ × ℝ × ℝ) :=
  {q | 0 < q.1 ∧ 0 < q.2.1 ∧ q.2.1 < 1 ∧ 0 ≤ q.2.2 ∧ q.2.2 < 1}

/-- Diversification parameterization `(λ, μ, ψ) ↦ (d, ν, s)`. -/
noncomputable def diversificationParams (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (netDiversification p.1 p.2.1, turnover p.1 p.2.1,
    fossilSamplingProp p.2.1 p.2.2)

/-- Speciation rate recovered from diversification parameters,
`λ = d / (1 - ν)`. -/
noncomputable def speciationOfParams (d nu : ℝ) : ℝ := d / (1 - nu)

/-- Extinction rate recovered from diversification parameters,
`μ = ν * d / (1 - ν)`. -/
noncomputable def extinctionOfParams (d nu : ℝ) : ℝ := nu * d / (1 - nu)

/-- Fossil-sampling rate recovered from diversification parameters,
`ψ = s * μ / (1 - s)` with `μ` the recovered extinction rate. -/
noncomputable def fossilRateOfParams (d nu s : ℝ) : ℝ :=
  s * extinctionOfParams d nu / (1 - s)

/-- Inverse diversification map `(d, ν, s) ↦ (λ, μ, ψ)`. -/
noncomputable def birthDeathRates (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (speciationOfParams q.1 q.2.1, extinctionOfParams q.1 q.2.1,
    fossilRateOfParams q.1 q.2.1 q.2.2)

/-- **Fossilized birth–death diversification parameterization, Eq. (2).**
For `λ > μ > 0` and `ψ ≥ 0`, the map
`(λ, μ, ψ) ↦ (d, ν, s)` with `d = λ - μ`, `ν = μ / λ` and
`s = ψ / (μ + ψ)` is a bijection onto
`(0, ∞) × (0, 1) × [0, 1)`, with inverse
`λ = d / (1 - ν)`, `μ = ν * d / (1 - ν)` and `ψ = s * μ / (1 - s)`.
Moreover `s` is the probability that a lineage leaves a fossil sample
before it goes extinct when only fossil sampling (rate `ψ`) and extinction
(rate `μ`) compete: for `μ > 0` and `ψ ≥ 0` it equals the competing-exponentials
integral `∫ t in Set.Ioi 0, ψ * Real.exp (-(μ + ψ) * t)`.
The full fossilized birth–death process also carries an extant sampling
probability `ρ ∈ (0, 1]` and an origin time `x₀ > 0`, which play no role
in this parameterization.

Source: A. Gavryushkina, T. A. Heath, D. T. Ksepka, T. Stadler, D. Welch,
A. J. Drummond, "Bayesian total-evidence dating reveals the recent crown
radiation of penguins", Systematic Biology (2017), Methods, "Modeling the
Speciation Process", Eq. (2), and Results (diversification parameters and the
comparison without sampled ancestors),
https://doi.org/10.1093/sysbio/syw060. -/
public theorem_wanted diversification_bijection :
    Set.BijOn diversificationParams birthDeathDomain diversificationCodomain ∧
      (∀ p ∈ birthDeathDomain, birthDeathRates (diversificationParams p) = p) ∧
      (∀ q ∈ diversificationCodomain,
        diversificationParams (birthDeathRates q) = q) ∧
      (∀ lam mu psi : ℝ, 0 < mu → mu < lam → 0 ≤ psi →
        lam = netDiversification lam mu / (1 - turnover lam mu) ∧
        mu = turnover lam mu * netDiversification lam mu /
          (1 - turnover lam mu) ∧
        psi = fossilSamplingProp mu psi * mu / (1 - fossilSamplingProp mu psi)) ∧
      ∀ mu psi : ℝ, 0 < mu → 0 ≤ psi →
        fossilSamplingProp mu psi =
          ∫ t in Set.Ioi (0 : ℝ), psi * Real.exp (-(mu + psi) * t)

end WantedExt.Biology.FossilizedBirthDeathWanted
