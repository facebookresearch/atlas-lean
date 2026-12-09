/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.StatisticalMechanics.SpinGlass.SherringtonKirkpatrick
public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.Stationary

/-!
# Data for finite SK heat-bath dynamics

The record keeps the law of the disorder separate from the dynamics at each realized set of
couplings. Its stochasticity and balance fields concern those realized dynamics.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace MathlibExt.Probability.SherringtonKirkpatrick

local notation "Config" => fun n : ℕ => Fin n → Bool
local notation "Edges" => fun n : ℕ => {p : Fin n × Fin n // Prod.fst p < Prod.snd p}
local notation "Disorder" => fun n : ℕ => Edges n → ℝ
local notation "Transition" => fun n : ℕ => Matrix (Config n) (Config n) ℝ

/-- **Data for finite SK heat-bath dynamics.** This record on `n` Boolean spins holds a
probability law on upper-triangle couplings and, for each realization, coupling, energy, local
field, normalized positive Gibbs weights, site and averaged stochastic matrices, and a continuous
rate matrix. The Gibbs weights satisfy detailed balance for the site matrices, the averaged
matrix and the rate matrix. The remaining fields store a distance to the Gibbs weights, two
mixing-time functions, conditional variances, and two Rayleigh gaps. No formulas are prescribed. -/
structure SKHeatBathData (n : ℕ) where
  /-- The probability law on the couplings indexed by `i < j`. -/
  disorderLaw : Measure (Disorder n)
  /-- The disorder law has total mass `1`. -/
  disorderLaw_probability : IsProbabilityMeasure disorderLaw
  /-- Coupling matrix entries for a given realization. -/
  coupling : Disorder n → Fin n → Fin n → ℝ
  /-- Energy of a configuration for a given realization. -/
  energy : Disorder n → Config n → ℝ
  /-- Local fields indexed by site, for each realization and configuration. -/
  localField : Disorder n → Config n → Fin n → ℝ
  /-- Gibbs mass of each configuration for a given realization. -/
  gibbs : Disorder n → Config n → ℝ
  /-- Each configuration has strictly positive Gibbs mass. -/
  gibbs_pos : ∀ J x, 0 < gibbs J x
  /-- The Gibbs masses sum to one. -/
  gibbs_sum : ∀ J, ∑ x, gibbs J x = 1
  /-- One update at a specified site for a given realization. -/
  siteKernel : Disorder n → Fin n → Transition n
  /-- Every site update is row-stochastic. -/
  site_stochastic : ∀ J i, siteKernel J i ∈ Matrix.rowStochastic ℝ (Config n)
  /-- The discrete update for a given realization. -/
  discreteKernel : Disorder n → Transition n
  /-- The discrete update is row-stochastic. -/
  discrete_stochastic : ∀ J, discreteKernel J ∈ Matrix.rowStochastic ℝ (Config n)
  /-- The continuous generator for a given realization. -/
  generator : Disorder n → Transition n
  /-- The continuous generator is a rate matrix. -/
  generator_rate : ∀ J, IsRateMatrix (generator J)
  /-- Detailed balance for the site updates with respect to the Gibbs weights. -/
  site_balance : ∀ J i, IsDetailedBalance (gibbs J) (siteKernel J i)
  /-- Detailed balance for the discrete update with respect to the Gibbs weights. -/
  discrete_balance : ∀ J, IsDetailedBalance (gibbs J) (discreteKernel J)
  /-- Detailed balance for the generator with respect to the Gibbs weights. -/
  generator_balance : ∀ J, IsDetailedBalance (gibbs J) (generator J)
  /-- Distance of a weight vector from the Gibbs weights, given the realization. -/
  totalVariation : Disorder n → (Config n → ℝ) → ℝ
  /-- Number of discrete steps for a given realization and tolerance. -/
  discreteMixingTime : Disorder n → ℝ → ℕ
  /-- Continuous mixing time for a given realization and tolerance. -/
  continuousMixingTime : Disorder n → ℝ → ℝ
  /-- Conditional variance of an observable at a given site and configuration. -/
  conditionalVariance : Disorder n → Fin n → (Config n → ℝ) → Config n → ℝ
  /-- Discrete Rayleigh gap for a given realization. -/
  discreteGap : Disorder n → ℝ
  /-- Continuous Rayleigh gap for a given realization. -/
  continuousGap : Disorder n → ℝ

/-- **Boolean encoding of an Ising spin.** In the SK convention, `false` is `-1` and `true` is
`1`. This gives the two values without unfolding the spin map. -/
theorem spin_values : spin false = -1 ∧ spin true = 1 := by
  constructor <;> rfl

end MathlibExt.Probability.SherringtonKirkpatrick
