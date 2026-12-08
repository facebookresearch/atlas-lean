/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Omics.ScVI
public import MathlibExt.Probability.Distributions.NegativeBinomial
public import Mathlib.Probability.ConditionalProbability

@[expose] public section

namespace WantedExt.Biology.ScVIZINBWanted

open MeasureTheory ProbabilityTheory
open Domains.Biology.Omics.ScVI
open scoped BigOperators

/-- **Conditional scVI zero-inflated negative-binomial likelihood.** Fix a cell's latent
representation `z`, cell-specific scaling factor `ℓ ≥ 0`, and batch label `s`. The decoder
outputs are `ρ = f_w z s` (positive expression frequencies summing to one over the finite
gene index `G`, a softmax output) and `π = f_h z s` (inflation probabilities in `[0, 1]`),
and the gene-specific inverse dispersions `θ g` are positive. The measure `P` is the cell's
law conditional on these fixed values. For each gene `g`, the triple
`(H g, W g, Y g)` of inflation indicator, expression rate and count has law
`geneLatentLaw (π g) (θ g) (ρ g) ℓ`: `H g` is Bernoulli with mean `π g`, `W g` is Gamma
with shape `θ g` and mean `ρ g`, and `Y g` given `W g` is Poisson with rate `ℓ * W g`.
The gene triples are jointly independent under `P`.

Write `μ g = ℓ * ρ g` and `x g ω = observe (H g ω, W g ω, Y g ω)` for the observed
count (`Y g ω` unless `H g ω`, in which case `0`). Then the observed counts are jointly
independent under `P`, and for every gene `g`:

* `Y g` has the negative-binomial mass `negBinomialReal (θ g) (μ g)`;
* `P(x g = 0) = π g + (1 - π g) * (θ g / (θ g + μ g)) ^ (θ g)`;
* for `1 ≤ k`, `P(x g = k) = (1 - π g) * (Γ (k + θ g) / (Γ (θ g) * k!)) *
  (θ g / (θ g + μ g)) ^ (θ g) * (μ g / (θ g + μ g)) ^ k`;
* `Y g` has mean `μ g` and variance `μ g + (μ g)^2 / θ g`, expressed by the count-law
  moment sums;
* `P(x g = 0) > 0`, and conditioning on an observed zero gives the Bernoulli inflation
  posterior `π g / (π g + (1 - π g) * (θ g / (θ g + μ g)) ^ (θ g))`.

The per-gene laws are proved for `geneLatentLaw` in `Domains.Biology.Omics.ScVI`
(`geneLatentLaw_map_count`, `geneLatentLaw_real_observe_zero`,
`geneLatentLaw_real_observe_of_ne_zero`, `integral_count_geneLatentLaw`,
`variance_count_geneLatentLaw`, `geneLatentLaw_cond_inflation`); this statement packages
them as a conditional random-variable model over finitely many genes. The Gaussian latent
prior and batch-specific lognormal scaling-factor prior precede this conditioning and
impose no further conditions on the conditional likelihood. The source states the model
for positive softmax frequencies over finitely many genes and does not print the variance
or the posterior formula.

Source: R. Lopez, J. Regier, M. B. Cole, M. I. Jordan and N. Yosef,
"Deep generative modeling for single-cell transcriptomics", Nature Methods 15 (2018),
1053–1058, Online Methods, "The scVI probabilistic model" and "Fast inference via
stochastic optimization", https://doi.org/10.1038/s41592-018-0229-2, PMCID: PMC6289068. -/
theorem_wanted scvi_zinb_likelihood
    {Ω G Z Batch : Type*} [MeasurableSpace Ω] [Fintype G]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (f_w : Z → Batch → G → ℝ) (f_h : Z → Batch → G → unitInterval)
    (z : Z) (s : Batch) (ℓ : ℝ) (θ : G → ℝ)
    (hℓ : 0 ≤ ℓ) (hθ : ∀ g, 0 < θ g)
    (hρpos : ∀ g, 0 < f_w z s g)
    (hρ : ∑ g, f_w z s g = 1)
    (W : G → Ω → ℝ) (Y : G → Ω → ℕ) (H : G → Ω → Bool)
    (hWmeas : ∀ g, Measurable (W g))
    (hYmeas : ∀ g, Measurable (Y g))
    (hHmeas : ∀ g, Measurable (H g))
    (hLaw : ∀ g, HasLaw (fun ω => (H g ω, W g ω, Y g ω))
      (geneLatentLaw (f_h z s g) (θ g) (f_w z s g) ℓ) P)
    (hGenes : iIndepFun (fun g ω => (H g ω, W g ω, Y g ω)) P) :
    let ρ : G → ℝ := fun g => f_w z s g
    let π : G → ℝ := fun g => f_h z s g
    let μ : G → ℝ := fun g => ℓ * ρ g
    iIndepFun (fun g ω => observe (H g ω, W g ω, Y g ω)) P ∧
    ∀ g,
      (∀ k : ℕ, P.real {ω | Y g ω = k} = negBinomialReal (θ g) (μ g) k) ∧
      P.real {ω | observe (H g ω, W g ω, Y g ω) = 0} =
        π g + (1 - π g) * (θ g / (θ g + μ g)) ^ (θ g) ∧
      (∀ k : ℕ, 1 ≤ k →
        P.real {ω | observe (H g ω, W g ω, Y g ω) = k} =
          (1 - π g) * (Real.Gamma ((k : ℝ) + θ g) /
            (Real.Gamma (θ g) * (k.factorial : ℝ))) *
            (θ g / (θ g + μ g)) ^ (θ g) * (μ g / (θ g + μ g)) ^ k) ∧
      HasSum (fun k : ℕ => (k : ℝ) * P.real {ω | Y g ω = k}) (μ g) ∧
      ((∑' k : ℕ, (k : ℝ) ^ 2 * P.real {ω | Y g ω = k}) -
        (∑' k : ℕ, (k : ℝ) * P.real {ω | Y g ω = k}) ^ 2 =
          μ g + (μ g) ^ 2 / θ g) ∧
      0 < P.real {ω | observe (H g ω, W g ω, Y g ω) = 0} ∧
      (cond P {ω | observe (H g ω, W g ω, Y g ω) = 0}).real {ω | H g ω = true} =
        π g / (π g + (1 - π g) * (θ g / (θ g + μ g)) ^ (θ g))

end WantedExt.Biology.ScVIZINBWanted
