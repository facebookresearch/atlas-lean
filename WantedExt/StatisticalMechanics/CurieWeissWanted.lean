/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import PhyslibExt.Chemistry.FiniteEnsembles
public import PhyslibExt.CondensedMatter.IsingModel.Gibbs
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.ProbabilityMassFunction.Integrals

open scoped BigOperators
open MeasureTheory Chemistry.FiniteEnsembles

namespace WantedExt.StatisticalMechanics

/-- The zero-field Curie–Weiss Hamiltonian, partition function, and Gibbs measure on `N ≥ 1`
Ising spins at inverse temperature `β > 0`, together with empirical magnetization, the uniform
reference probability measure, normalized partition function, normalized pressure, and expectation.
The returned data carry their defining formulas, the discrete magnetization range, and both
normalizations of the Gibbs weights. Partition functions and pressure are specified for every real
parameter, including the convention `p 0 = 0`. Expectation is integration against the Gibbs measure,
equivalently the probability-weighted finite sum. The finite Boolean configuration space supplies
finiteness, nonemptiness, and measurable singleton sets.

Sources: S. Friedli and Y. Velenik, *Statistical Mechanics of Lattice Systems*, Cambridge
University Press (2017), Chapter 2, Definition 2.1, https://doi.org/10.1017/9781316882603;
R. S. Ellis, *Entropy, Large Deviations, and Statistical Mechanics*, Springer (1985),
Chapter IV, §IV.4, https://doi.org/10.1007/978-1-4613-8533-2. -/
public def_wanted curieWeiss (N : ℕ) (hN : 1 ≤ N) (β : ℝ) (hβ : 0 < β) :
    let Ω := StatMech.ConfigSpace (Fin N)
    Σ m : Ω → ℝ,
    Σ H : Ω → ℝ,
    Σ ν : Measure Ω,
    Σ Z : ℝ → ℝ,
    Σ Ztilde : ℝ → ℝ,
    Σ p : ℝ → ℝ,
    Σ μ : PMF Ω,
    {expectation : (Ω → ℝ) → ℝ //
      (∀ σ : Ω, m σ = (∑ i, StatMech.Ising.spin σ i) / (N : ℝ)) ∧
      (∀ σ : Ω, ∃ k : ℕ, k ≤ N ∧ m σ = -1 + 2 * (k : ℝ) / (N : ℝ)) ∧
      (∀ σ : Ω, H σ = -((∑ i, StatMech.Ising.spin σ i) ^ 2) / (2 * (N : ℝ)) ∧
        H σ = -((N : ℝ) / 2) * m σ ^ 2) ∧
      ν = Measure.uniformOfFinset Finset.univ ∧
      IsProbabilityMeasure ν ∧
      (∀ σ : Ω, (ν {σ}).toReal = ((2 : ℝ) ^ N)⁻¹) ∧
      Z = partitionFunction H ∧
      (∀ t : ℝ, Z t = ∑ σ : Ω, Real.exp (-t * H σ)) ∧
      (∀ t : ℝ, Ztilde t = ((2 : ℝ) ^ N)⁻¹ * Z t ∧
        Ztilde t = ∫ σ, Real.exp (t * (N : ℝ) / 2 * m σ ^ 2) ∂ν) ∧
      (∀ t : ℝ, p t = Real.log (Ztilde t) / (N : ℝ) ∧
        p t = Real.log (Z t) / (N : ℝ) - Real.log 2) ∧
      p 0 = 0 ∧
      (∀ σ : Ω, μ σ = ENNReal.ofReal (boltzmannProb H β σ) ∧
        (μ.toMeasure {σ}).toReal = Real.exp (-β * H σ) / Z β ∧
        (μ.toMeasure {σ}).toReal =
          ((2 : ℝ) ^ N)⁻¹ * Real.exp (β * (N : ℝ) / 2 * m σ ^ 2) / Ztilde β) ∧
      (∀ f : Ω → ℝ, expectation f = ∫ σ, f σ ∂μ.toMeasure ∧
        expectation f = ∑ σ : Ω, (μ σ).toReal * f σ)}

end WantedExt.StatisticalMechanics
