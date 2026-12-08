/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.MeasureTheory.Measure.Sum
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.Moments.Variance

@[expose] public section

namespace WantedExt.Biology.HierarchicalPoissonGammaSpikeInWanted

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

/-- Indicator that gene `i` is biological (`1`) rather than a spike-in (`0`):
`1` when `i.val < q0`, else `0`. -/
def biologicalIndicator (q0 : ℕ) {q : ℕ} (i : Fin q) : ℝ :=
  if i.val < q0 then 1 else 0

/-- Mean expression `m_{ij} = φ_j ^ I_i * s_j * μ_i`, where `I_i` is `1` for
biological genes and `0` for spike-ins. -/
noncomputable def marginalMean (q0 : ℕ) {q n : ℕ} (mu : Fin q → ℝ≥0)
    (phi : Fin n → ℝ≥0) (s : Fin n → ℝ≥0) (i : Fin q) (j : Fin n) : ℝ :=
  (phi j : ℝ) ^ (if i.val < q0 then (1 : ℕ) else 0) * (s j : ℝ) * (mu i : ℝ)

/-- Marginal variance `m + θ * m ^ 2 + I * δ * (θ + 1) * m ^ 2`, where `m` is
`marginalMean` and `I` is `biologicalIndicator`. -/
noncomputable def marginalVariance (q0 : ℕ) {q n : ℕ} (mu : Fin q → ℝ≥0)
    (phi : Fin n → ℝ≥0) (s : Fin n → ℝ≥0) (theta : ℝ) (delta : Fin q → ℝ)
    (i : Fin q) (j : Fin n) : ℝ :=
  let m := marginalMean q0 mu phi s i j
  let ind := biologicalIndicator q0 i
  m + theta * m ^ 2 + ind * delta i * (theta + 1) * m ^ 2

/-- Negative-binomial mass with mean `m` and dispersion `theta` (size `1 / theta`),
in Gamma-function form. -/
noncomputable def nbDispPmf (m theta : ℝ) (k : ℕ) : ℝ :=
  Real.Gamma (1 / theta + (k : ℝ)) / (Real.Gamma ((k : ℝ) + 1) * Real.Gamma (1 / theta)) *
    (1 / (1 + theta * m)) ^ (1 / theta) * (theta * m / (1 + theta * m)) ^ k

/-- Negative-binomial law with mean `m` and dispersion `theta` as a measure on `ℕ`. -/
noncomputable def nbDispMeasure (m theta : ℝ) : Measure ℕ :=
  Measure.sum fun k => ENNReal.ofReal (nbDispPmf m theta k) • Measure.dirac k

/-- Poisson rate for gene `i` in cell `j` given random-effect values: `φ * ν * μ * ρ`
for biological genes, `ν * μ` for spike-ins (nonnegative parts of the values). -/
def poissonRate (q0 : ℕ) {q n : ℕ} (mu : Fin q → ℝ≥0) (phi : Fin n → ℝ≥0)
    (i : Fin q) (j : Fin n) (nuVal rhoVal : ℝ) : ℝ≥0 :=
  if i.val < q0 then phi j * nuVal.toNNReal * mu i * rhoVal.toNNReal
  else nuVal.toNNReal * mu i

/-- **Hierarchical Poisson-gamma model with spike-in genes (BASiCS).**
Counts `X_{ij}` of gene `i` in cell `j` are conditionally Poisson given cell random
effects `nu_j` and gene-cell effects `rho_{ij}`: biological genes (`i.val < q0`) have
rate `φ_j * ν_j * μ_i * ρ_{ij}` and spike-ins have rate `ν_j * μ_i`, independently
across genes and cells given the effects. The effects are mutually independent with
`ν_j ~ Gamma(1 / θ, 1 / (s_j * θ))` and `ρ_{ij} ~ Gamma(1 / δ_i, 1 / δ_i)` in
shape-rate form. Writing `I_i` for the biological indicator and
`m_{ij} = φ_j ^ I_i * s_j * μ_i`, the marginal moments are `E[X_{ij}] = m_{ij}`
and `Var(X_{ij}) = m + θ * m ^ 2 + I * δ * (θ + 1) * m ^ 2`, and each spike-in
count has the negative-binomial law with mean `s_j * μ_i` and dispersion `θ`.

Positivity of rates, size factors, capture efficiencies, `θ` and `δ`, as well as
measurability of all random variables, are standard source-backed conditions supplied
for the formal statement. `Fin q` and `Fin n` relabel genes `1, …, q` and cells
`1, …, n`; `rho` for spike-ins is auxiliary and unused by the likelihood.

Source: C. A. Vallejos, J. C. Marioni and S. Richardson, "BASiCS: Bayesian Analysis
of Single-Cell Sequencing Data", PLoS Computational Biology 11(6) (2015), e1004333,
Materials and Methods, "The BASiCS model", Equations (1)-(5),
https://doi.org/10.1371/journal.pcbi.1004333, PMCID PMC4480965. -/
public theorem_wanted hierarchical_poisson_gamma_spike_in
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (q0 q n : ℕ) (hq0 : q0 ≤ q) (hq : 0 < q) (hn : 0 < n)
    (mu : Fin q → ℝ≥0) (hmu : ∀ i, 0 < mu i)
    (phi : Fin n → ℝ≥0) (hphi : ∀ j, 0 < phi j)
    (s : Fin n → ℝ≥0) (hs : ∀ j, 0 < s j)
    (theta : ℝ) (htheta : 0 < theta)
    (delta : Fin q → ℝ) (hdelta : ∀ i, 0 < delta i)
    (X : Fin q → Fin n → Ω → ℕ)
    (nu : Fin n → Ω → ℝ) (rho : Fin q → Fin n → Ω → ℝ)
    (hX : ∀ i j, Measurable (X i j))
    (hnu : ∀ j, Measurable (nu j)) (hrho : ∀ i j, Measurable (rho i j))
    (hnuLaw : ∀ j, HasLaw (nu j) (gammaMeasure (1 / theta) (1 / ((s j : ℝ) * theta))) P)
    (hrhoLaw : ∀ i j, HasLaw (rho i j) (gammaMeasure (1 / delta i) (1 / delta i)) P)
    (hIndep : iIndepFun (Sum.elim nu (fun p : Fin q × Fin n => rho p.1 p.2)) P)
    (hlikelihood : condDistrib (fun ω (p : Fin q × Fin n) => X p.1 p.2 ω)
      (fun ω => (fun j => nu j ω, fun i j => rho i j ω)) P
      =ᵐ[P.map (fun ω => (fun j => nu j ω, fun i j => rho i j ω))]
      fun p => Measure.pi (fun q : Fin q × Fin n =>
        poissonMeasure (poissonRate q0 mu phi q.1 q.2 (p.1 q.2) (p.2 q.1 q.2)))) :
    (∀ j, Integrable (nu j) P ∧ (∫ ω, nu j ω ∂P) = (s j : ℝ)) ∧
    (∀ j, variance (nu j) P = (s j : ℝ) ^ 2 * theta) ∧
    (∀ i j, Integrable (rho i j) P ∧ (∫ ω, rho i j ω ∂P) = 1) ∧
    (∀ i j, variance (rho i j) P = delta i) ∧
    (∀ i j, Integrable (fun ω => (X i j ω : ℝ)) P ∧
      (∫ ω, (X i j ω : ℝ) ∂P) = marginalMean q0 mu phi s i j) ∧
    (∀ i j, variance (fun ω => (X i j ω : ℝ)) P =
      marginalVariance q0 mu phi s theta delta i j) ∧
    (∀ i j, ¬(i.val < q0) →
      HasLaw (X i j) (nbDispMeasure ((s j : ℝ) * (mu i : ℝ)) theta) P)

end WantedExt.Biology.HierarchicalPoissonGammaSpikeInWanted
