/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.StatisticalGenetics.BOLTLMMVariational

@[expose] public section

namespace WantedExt.Biology.SpikeAndSlabELBOWanted

open MeasureTheory ProbabilityTheory InformationTheory
open MathlibExt.Biology.StatisticalGenetics.BOLTLMMVariational
open scoped ENNReal

/-- A variational factor `ψ δ₀ + (1 - ψ) N(μ, s²)`, with spike probability `ψ`
and slab standard deviation `s`. Its probability interpretation requires `0 < ψ < 1`
and `s > 0`. -/
noncomputable def spikeAndSlabFactor (ψ μ s : ℝ) : Measure ℝ :=
  ENNReal.ofReal ψ • Measure.dirac 0 +
    ENNReal.ofReal (1 - ψ) • gaussianReal μ (Real.toNNReal (s ^ 2))

/-- Bernoulli divergence of the spike probabilities plus the variational slab weight
times the Gaussian divergence from `N(μ, s²)` to `N(0, σ2)`. -/
noncomputable def spikeAndSlabKL (p₀ σ2 ψ μ s : ℝ) : ℝ :=
  ψ * Real.log (ψ / p₀) + (1 - ψ) * Real.log ((1 - ψ) / (1 - p₀)) +
    (1 - ψ) / 2 * ((μ ^ 2 + s ^ 2) / σ2 - 1 - Real.log (s ^ 2 / σ2))

/-- **Spike-and-slab variational KL and ELBO for genome-wide Gaussian regression.**
For covariate-adjusted phenotype `y` and genotype matrix `X`, assume `0 < p₀ < 1`, `0 < σ2`,
`0 < σe2`, and for every `j`, `0 < ψⱼ < 1` and `0 < sⱼ`. The prior is `p₀ δ₀ + (1 - p₀) N(0, σ2)`
(spike probability `p₀`, slab variance `σ2`), and `q` is the product of the factors
`ψⱼ δ₀ + (1 - ψⱼ) N(μⱼ, sⱼ²)`. Each factor is admissible and its finite KL divergence
is the Bernoulli spike-weight divergence plus the slab weight times the Gaussian
divergence. Consequently, the existing mean-field `elbo` equals the negative expected
residual sum of squares divided by `2 * σe2`, the Gaussian normalization term, and
the negative sum of these coordinate divergences.

Admissibility and explicit KL finiteness prevent `ENNReal.toReal` from masking an
infinite divergence. The source's minibatch Monte Carlo objective is an approximation;
no equality for arbitrary finite samples or stochastic-optimizer convergence is asserted.

Source: H. Loya, G. Kalantzis, F. Cooper and P. F. Palamara,
"A scalable variational inference approach for increased mixed-model association power",
Nature Genetics (2025), Methods, equations (1)–(4),
https://doi.org/10.1038/s41588-024-02044-7. -/
public theorem_wanted kl_elbo_eq (N M : ℕ) (X : Matrix (Fin N) (Fin M) ℝ)
    (y : Fin N → ℝ) (p₀ σ2 σe2 : ℝ) (ψ μ s : Fin M → ℝ)
    (hp₀_pos : 0 < p₀) (hp₀_lt_one : p₀ < 1)
    (hσ2 : 0 < σ2) (hσe2 : 0 < σe2)
    (hψ_pos : ∀ j, 0 < ψ j) (hψ_lt_one : ∀ j, ψ j < 1)
    (hs : ∀ j, 0 < s j) :
    let π := mixturePrior (Real.toNNReal (1 - p₀)) (Real.toNNReal σ2) 0
    let q := fun j => spikeAndSlabFactor (ψ j) (μ j) (s j)
    (∀ j, IsAdmissible π (q j) ∧ klDiv (q j) π ≠ ∞ ∧
      (klDiv (q j) π).toReal = spikeAndSlabKL p₀ σ2 (ψ j) (μ j) (s j)) ∧
    elbo X y σe2 π q =
      -(∫ β : Fin M → ℝ, ∑ i, (y i - ∑ j, X i j * β j) ^ 2 ∂(Measure.pi q)) /
          (2 * σe2) -
        (N : ℝ) / 2 * Real.log (2 * Real.pi * σe2) -
        ∑ j, spikeAndSlabKL p₀ σ2 (ψ j) (μ j) (s j)

end WantedExt.Biology.SpikeAndSlabELBOWanted
