/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Set.Operations
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

namespace WantedExt.Biology.FossilizedBirthDeathWanted

open MeasureTheory

/-- Net diversification rate `d = λ - μ` of a birth–death process with
speciation rate `λ` and extinction rate `μ`.

Source: A. Gavryushkina, T. A. Heath, D. T. Ksepka, T. Stadler, D. Welch, A. J. Drummond,
"Bayesian total-evidence dating reveals the recent crown radiation of penguins", Systematic
Biology (2017), Methods, "Modeling the Speciation Process", Eq. (2),
https://doi.org/10.1093/sysbio/syw060. -/
noncomputable def netDiversification (lam mu : ℝ) : ℝ := lam - mu

/-- Turnover `ν = μ / λ`, the extinction rate relative to speciation (`0` when `λ = 0`, by the
convention `x / 0 = 0`).

Source: A. Gavryushkina, T. A. Heath, D. T. Ksepka, T. Stadler, D. Welch, A. J. Drummond,
"Bayesian total-evidence dating reveals the recent crown radiation of penguins", Systematic
Biology (2017), Methods, "Modeling the Speciation Process", Eq. (2),
https://doi.org/10.1093/sysbio/syw060. -/
noncomputable def turnover (lam mu : ℝ) : ℝ := mu / lam

/-- Fossil-sampling proportion `s = ψ / (μ + ψ)` for extinction rate `μ`
and fossil-sampling rate `ψ` (`0` when `μ + ψ = 0`, by the convention `x / 0 = 0`).

Source: A. Gavryushkina, T. A. Heath, D. T. Ksepka, T. Stadler, D. Welch, A. J. Drummond,
"Bayesian total-evidence dating reveals the recent crown radiation of penguins", Systematic
Biology (2017), Methods, "Modeling the Speciation Process", Eq. (2),
https://doi.org/10.1093/sysbio/syw060. -/
noncomputable def fossilSamplingProp (mu psi : ℝ) : ℝ := psi / (mu + psi)

/-- Birth–death rate triples: the set of triples `(λ, μ, ψ)` of real numbers with `λ > μ > 0` and
`ψ ≥ 0`. -/
def birthDeathDomain : Set (ℝ × ℝ × ℝ) :=
  {p | 0 < p.2.1 ∧ p.2.1 < p.1 ∧ 0 ≤ p.2.2}

/-- Diversification triples: the set of triples `(d, ν, s)` of real numbers with `d > 0`,
`0 < ν < 1` and `0 ≤ s < 1`. -/
def diversificationCodomain : Set (ℝ × ℝ × ℝ) :=
  {q | 0 < q.1 ∧ 0 < q.2.1 ∧ q.2.1 < 1 ∧ 0 ≤ q.2.2 ∧ q.2.2 < 1}

/-- Diversification parameterization `(λ, μ, ψ) ↦ (d, ν, s)` with `d = λ - μ`, `ν = μ / λ` and
`s = ψ / (μ + ψ)` (`ν = 0` when `λ = 0` and `s = 0` when `μ + ψ = 0`, by the convention
`x / 0 = 0`).

Source: A. Gavryushkina, T. A. Heath, D. T. Ksepka, T. Stadler, D. Welch, A. J. Drummond,
"Bayesian total-evidence dating reveals the recent crown radiation of penguins", Systematic
Biology (2017), Methods, "Modeling the Speciation Process", Eq. (2),
https://doi.org/10.1093/sysbio/syw060. -/
noncomputable def diversificationParams (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (netDiversification p.1 p.2.1, turnover p.1 p.2.1,
    fossilSamplingProp p.2.1 p.2.2)

/-- The rate `λ = d / (1 - ν)` of diversification parameters `d` and `ν` (`0` when `ν = 1`, by the
convention `x / 0 = 0`). -/
noncomputable def speciationOfParams (d nu : ℝ) : ℝ := d / (1 - nu)

/-- The rate `μ = νd / (1 - ν)` of diversification parameters `d` and `ν` (`0` when `ν = 1`, by
the convention `x / 0 = 0`). -/
noncomputable def extinctionOfParams (d nu : ℝ) : ℝ := nu * d / (1 - nu)

/-- The rate `ψ = sμ / (1 - s)` of diversification parameters `d`, `ν` and `s`, with
`μ = νd / (1 - ν)` (`μ = 0` when `ν = 1` and `ψ = 0` when `s = 1`, by the convention
`x / 0 = 0`). -/
noncomputable def fossilRateOfParams (d nu s : ℝ) : ℝ :=
  s * extinctionOfParams d nu / (1 - s)

/-- The map `(d, ν, s) ↦ (d / (1 - ν), νd / (1 - ν), sμ / (1 - s))` with `μ = νd / (1 - ν)`, each
quotient taken as `0` when its denominator is `0`, by the convention `x / 0 = 0`. -/
noncomputable def birthDeathRates (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (speciationOfParams q.1 q.2.1, extinctionOfParams q.1 q.2.1,
    fossilRateOfParams q.1 q.2.1 q.2.2)

/-- **Fossilized birth–death diversification parameterization, Eq. (2).**
For `λ > μ > 0` and `ψ ≥ 0`, the map
`(λ, μ, ψ) ↦ (d, ν, s)` with `d = λ - μ`, `ν = μ / λ` and
`s = ψ / (μ + ψ)` is a bijection onto
`(0, ∞) × (0, 1) × [0, 1)`, with inverse
`λ = d / (1 - ν)`, `μ = νd / (1 - ν)` and `ψ = sμ / (1 - s)`.
Moreover, for `μ > 0` and `ψ ≥ 0`, $s = \int_0^\infty \psi e^{-(\mu + \psi) t}\,dt$.

Source: A. Gavryushkina, T. A. Heath, D. T. Ksepka, T. Stadler, D. Welch,
A. J. Drummond, "Bayesian total-evidence dating reveals the recent crown
radiation of penguins", Systematic Biology (2017), Methods, "Modeling the
Speciation Process", Eq. (2), which defines `d`, `ν` and `s`,
https://doi.org/10.1093/sysbio/syw060. The source does not prove the bijection, its inverse or
the integral identity. -/
public theorem_wanted diversification_bijection :
    Set.BijOn diversificationParams birthDeathDomain diversificationCodomain ∧
      (∀ p ∈ birthDeathDomain, birthDeathRates (diversificationParams p) = p) ∧
      (∀ q ∈ diversificationCodomain,
        diversificationParams (birthDeathRates q) = q) ∧
      ∀ mu psi : ℝ, 0 < mu → 0 ≤ psi →
        fossilSamplingProp mu psi =
          ∫ t in Set.Ioi (0 : ℝ), psi * Real.exp (-(mu + psi) * t)

end WantedExt.Biology.FossilizedBirthDeathWanted
