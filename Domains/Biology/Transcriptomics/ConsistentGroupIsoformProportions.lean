/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.Bayesian.DirichletMultinomial
public import MathlibExt.Probability.Distributions.BetaMoments
import Mathlib.Probability.Independence.Integration

/-!
# Consistent-group hierarchical model for isoform proportions across RNA-seq samples

The MSIQ model of W. V. Li, A. Zhao, S. Zhang and J. J. Li for one gene with `n + 1` isoforms
(indexed by `Fin (n + 1)`) and a finite type `D` of RNA-seq samples. Sample `d` has
`p.reads d` reads, and `p.lik d i j` is the generating probability `h_{i,j}^{(d)}` of read `i`
of sample `d` given that it comes from isoform `j`. The source computes it from the exons hit by
the two ends of the read and from a fragment-length model; this file takes the numbers
`p.lik d i j` as data. The latent variables are the isoform origins `Z : p.Origins` of the reads
and the indicators `E : D → Bool` of the consistent group. The parameters are the proportions
`α` shared by the consistent samples, the proportions `β d` of each sample and the probability
`γ` that a sample is consistent; sample `d` has the proportions `α` if `E d` and `β d`
otherwise.

## Main definitions

* `ReadData`: the read counts `n_d` and the generating probabilities `h_{i,j}^{(d)}`.
* `proportions E α β d`: `τ^(d) = E_d α + (1 - E_d) β^(d)`, that is `α` if `E d` and `β d`
  otherwise.
* `consistencyPrior E γ`: `∏_d γ^{E_d} (1 - γ)^{1 - E_d}`.
* `ReadData.readLik`, `ReadData.completeLik`: `∏_{d,i} h_{i,Z_i}^{(d)}` and
  `∏_{d,i} h_{i,Z_i}^{(d)} τ^{(d)}_{Z_i}`.
* `marginalLik λ k = B(λ + k) / B(λ)`, with `B` the multivariate Beta function.
* `ReadData.pooledCounts`, `ReadData.collapsedLik`, `ReadData.collapsedJoint`: the isoform
  counts of the consistent samples, and the joint probability of the reads, `Z` and `E` given `γ`
  once `α` and every `β d` are integrated out.
* `paramPrior λ a b`: `Dir(λ)` for `α` and for every `β d`, and `Beta(a, b)` for `γ`, all
  independent; `ReadData.jointWeight`, `ReadData.evidence`, `ReadData.latentPosterior` and
  `ReadData.posteriorMean`: the density of the reads, `Z` and `E` given the parameters, its
  integral `P(R, Z, E)`, the posterior of `(Z, E)` and the posterior mean of `α_j`.
* `ReadData.consistentOdds`, `ReadData.consistentConditional`, `ReadData.updateOrigin`,
  `ReadData.originConditional`: the full conditionals of the Gibbs sampler for `E_d` and for an
  origin `Z_i^{(d)}`.
* `ReadData.consistentDraw`, `ReadData.msiqEstimator`: the proportions `α^{(t)}` of one draw and
  their average over the draws `t = 1, …, T`.

## Main results

* `lintegral_jointWeight` and `evidence_eq`: integrating out `α` and the `β d` (by
  Dirichlet–multinomial conjugacy) gives `ReadData.collapsedJoint`, and integrating out `γ` too
  gives `P(R, Z, E)` in closed form.
* The full conditionals: `withDensity_collapsedJoint` (`Beta(a, b)` weighted by the collapsed
  joint probability is a multiple of `Beta(ΣE + a, D - ΣE + b)`), `collapsedJoint_update_div` and
  `consistentConditional_eq` (for `0 < γ < 1` and a nonzero `ReadData.readLik`, `E_d` is
  Bernoulli with odds `ReadData.consistentOdds`) and `sum_originConditional` with
  `originConditional_nonneg` (for `0 ≤ γ ≤ 1`, the full conditional of an origin is a probability
  vector when its normalizer is nonzero).
* `lintegral_ofReal_mul_jointWeight` and `ofReal_consistentDraw`: for `(Z, E)` of positive
  evidence, `α^{(t)}_j` is the posterior mean of `α_j` given `Z` and `E`, and it is the mean of
  `Dir(λ + pooled counts)`.
* `posteriorMean_eq_sum`: the posterior mean of `α_j` given the reads is the average of
  `α^{(t)}_j` over the posterior of `(Z, E)`.
* `tendsto_msiqEstimator` (Lemma 2.1, consistency of the estimator): if the visit frequencies of
  the draws of `(Z, E)` converge to the posterior of `(Z, E)`, the MSIQ estimator converges to the
  posterior mean of `α`.

Every result above holds for `λ_j > 0` and `h_{i,j}^{(d)} ≥ 0`, and every one that integrates
against `paramPrior` or `Beta(a, b)` also assumes `a > 0` and `b > 0`. `ReadData.jointWeight`
reads the product of the `h`, each factor `τ` and the prior of `E` through `ENNReal.ofReal`;
`ae_jointWeight_eq_ofReal` shows that it equals `ENNReal.ofReal` of `ReadData.completeLik` times
`consistencyPrior` for `paramPrior`-almost every parameter.

The ergodic theorem for the Gibbs chain, which the source uses for the almost sure convergence of
averages along the chain, is not proved here: `tendsto_msiqEstimator` takes the convergence of the
visit frequencies as a hypothesis. The Gibbs sampler is not defined as a Markov kernel.

## References

* W. V. Li, A. Zhao, S. Zhang and J. J. Li, *MSIQ: Joint Modeling of Multiple RNA-seq Samples
  for Accurate Isoform Quantification*, arXiv:1603.05915v3 (2017),
  <https://doi.org/10.48550/arXiv.1603.05915>, Section 2 and the supplementary proof of
  Lemma 2.1.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Finset
open Cslib.MachineLearning.Bayesian
open scoped ENNReal

namespace Domains.Biology.Transcriptomics.ConsistentGroupIsoformProportions

/-- **Read data of a gene.** A gene with `n + 1` isoforms and samples indexed by `D`: sample `d`
has `reads d` reads, and `lik d i j` is the generating probability `h_{i,j}^{(d)}` of read `i` of
sample `d` given that it comes from isoform `j`.

Source: W. V. Li, A. Zhao, S. Zhang and J. J. Li, *MSIQ: Joint Modeling of Multiple RNA-seq Samples
for Accurate Isoform Quantification*, arXiv:1603.05915v3 (2017),
<https://doi.org/10.48550/arXiv.1603.05915>, Section 2.2 (the reads `R^{(d)}` and their number
`n_d`) and Section 2.4 (the generating probabilities `h_{i,j}^{(d)}` in (2.1)). -/
structure ReadData (D : Type*) (n : ℕ) where
  /-- The number `n_d` of reads of sample `d`. -/
  reads : D → ℕ
  /-- The generating probability `h_{i,j}^{(d)}` of read `i` of sample `d` given isoform `j`. -/
  lik : (d : D) → Fin (reads d) → Fin (n + 1) → ℝ

/-- **Isoform proportions of the samples.** For indicators `E`, shared proportions `α` and sample
proportions `β`, sample `d` has the proportions
$$\tau^{(d)} = E_d\,\alpha + (1 - E_d)\,\beta^{(d)},$$
that is `α` if `E d` and `β d` otherwise.

Source: W. V. Li, A. Zhao, S. Zhang and J. J. Li, *MSIQ: Joint Modeling of Multiple RNA-seq Samples
for Accurate Isoform Quantification*, arXiv:1603.05915v3 (2017),
<https://doi.org/10.48550/arXiv.1603.05915>, Section 2.3, the display for `τ^{(d)}`. -/
def proportions {D : Type*} {n : ℕ} (E : D → Bool) (α : Fin (n + 1) → ℝ)
    (β : D → Fin (n + 1) → ℝ) (d : D) : Fin (n + 1) → ℝ :=
  if E d then α else β d

/-- **Number of consistent samples.** The number `∑_d E_d` of samples `d` with `E d`.

Source: W. V. Li, A. Zhao, S. Zhang and J. J. Li, *MSIQ: Joint Modeling of Multiple RNA-seq Samples
for Accurate Isoform Quantification*, arXiv:1603.05915v3 (2017),
<https://doi.org/10.48550/arXiv.1603.05915>, Section 2.5, the count `∑_d E_d` in (2.5). -/
def numConsistent {D : Type*} [Fintype D] (E : D → Bool) : ℕ := #{d | E d = true}

/-- **Number of samples outside the consistent group.** The number `D - ∑_d E_d` of samples `d`
with `E d = false`.

Source: W. V. Li, A. Zhao, S. Zhang and J. J. Li, *MSIQ: Joint Modeling of Multiple RNA-seq Samples
for Accurate Isoform Quantification*, arXiv:1603.05915v3 (2017),
<https://doi.org/10.48550/arXiv.1603.05915>, Section 2.5, the count `D - ∑_d E_d` in (2.5). -/
def numInconsistent {D : Type*} [Fintype D] (E : D → Bool) : ℕ := #{d | E d = false}

/-- **Prior probability of the consistent-group indicators.** For indicators `E` and `γ`,
$$P(E \mid \gamma) = \prod_d \gamma^{E_d} (1 - \gamma)^{1 - E_d},$$
the probability of `E` when the `E_d` are independent Bernoulli(`γ`) variables and
`0 ≤ γ ≤ 1`.

Source: W. V. Li, A. Zhao, S. Zhang and J. J. Li, *MSIQ: Joint Modeling of Multiple RNA-seq Samples
for Accurate Isoform Quantification*, arXiv:1603.05915v3 (2017),
<https://doi.org/10.48550/arXiv.1603.05915>, Section 2.3 (`E_d | γ ∼ Bernoulli(γ)`) and Section 2.4
(the factor `P(E | γ)`). -/
def consistencyPrior {D : Type*} [Fintype D] (E : D → Bool) (γ : ℝ) : ℝ :=
  ∏ d, if E d then γ else 1 - γ

/-- **Dirichlet–multinomial marginal likelihood.** For parameters `λ` and counts `k`,
$$\frac{B(\lambda + k)}{B(\lambda)}, \qquad B(\lambda) = \frac{\prod_j \Gamma(\lambda_j)}
{\Gamma(\sum_j \lambda_j)}.$$
For positive `λ`, `ofReal_marginalLik` shows that it is the probability of every sequence of
labels with counts `k` when the label probabilities are drawn from `Dir(λ)`.

Source: W. V. Li, A. Zhao, S. Zhang and J. J. Li, *MSIQ: Joint Modeling of Multiple RNA-seq Samples
for Accurate Isoform Quantification*, arXiv:1603.05915v3 (2017),
<https://doi.org/10.48550/arXiv.1603.05915>, Section 2.5, the Dirichlet integral `B(λ)` and the
Gamma-function quotients `B_1` and `B_0^{(d)}`. -/
noncomputable def marginalLik {n : ℕ} (lam : Fin (n + 1) → ℝ) (k : Fin (n + 1) → ℕ) : ℝ :=
  multiBeta (fun j ↦ lam j + k j) / multiBeta lam

/-- **Prior of the parameters.** The law of the parameters `((α, β), γ)`: `α` and every `β d` are
`Dir(λ)`-distributed and `γ` is `Beta(a, b)`-distributed, all independent.

Source: W. V. Li, A. Zhao, S. Zhang and J. J. Li, *MSIQ: Joint Modeling of Multiple RNA-seq Samples
for Accurate Isoform Quantification*, arXiv:1603.05915v3 (2017),
<https://doi.org/10.48550/arXiv.1603.05915>, Section 2.3, the priors `Dirichlet(λ)` of `α` and
`β^{(d)}` and `γ ∼ Beta(a, b)`. -/
noncomputable def paramPrior {D : Type*} [Fintype D] {n : ℕ} (lam : Fin (n + 1) → ℝ)
    (a b : ℝ) : Measure (((Fin (n + 1) → ℝ) × (D → Fin (n + 1) → ℝ)) × ℝ) :=
  ((dirichletMeasure lam).prod (Measure.pi fun _ : D ↦ dirichletMeasure lam)).prod
    (betaMeasure a b)

namespace ReadData

variable {D : Type*} [Fintype D] {n : ℕ} (p : ReadData D n)

/-- **Isoform origins of the reads.** An assignment `Z` of an isoform `Z d i` to read `i` of
every sample `d`.

Source: W. V. Li, A. Zhao, S. Zhang and J. J. Li, *MSIQ: Joint Modeling of Multiple RNA-seq Samples
for Accurate Isoform Quantification*, arXiv:1603.05915v3 (2017),
<https://doi.org/10.48550/arXiv.1603.05915>, Section 2.3, the hidden origins `Z^{(d)}`. -/
abbrev Origins : Type _ := (d : D) → Fin (p.reads d) → Fin (n + 1)

/-- **Generating probability of the reads.** For origins `Z`,
$$\prod_d \prod_i h^{(d)}_{i, Z^{(d)}_i}.$$

Source: W. V. Li, A. Zhao, S. Zhang and J. J. Li, *MSIQ: Joint Modeling of Multiple RNA-seq Samples
for Accurate Isoform Quantification*, arXiv:1603.05915v3 (2017),
<https://doi.org/10.48550/arXiv.1603.05915>, Section 2.4, the factor
`∏ (h_{i,j}^{(d)})^{I_{i,j}^{(d)}}` in (2.2). -/
def readLik (Z : p.Origins) : ℝ := ∏ d, ∏ i, p.lik d i (Z d i)

/-- **Complete-data likelihood.** For sample proportions `τ` and origins `Z`,
$$P(R, Z \mid \tau) = \prod_d \prod_i h^{(d)}_{i, Z^{(d)}_i}\, \tau^{(d)}_{Z^{(d)}_i}.$$

Source: W. V. Li, A. Zhao, S. Zhang and J. J. Li, *MSIQ: Joint Modeling of Multiple RNA-seq Samples
for Accurate Isoform Quantification*, arXiv:1603.05915v3 (2017),
<https://doi.org/10.48550/arXiv.1603.05915>, Section 2.4, (2.1) and the display for
`P(R, Z | τ, E)`. -/
def completeLik (τ : D → Fin (n + 1) → ℝ) (Z : p.Origins) : ℝ :=
  ∏ d, ∏ i, p.lik d i (Z d i) * τ d (Z d i)

/-- **Pooled isoform counts of the consistent group.** For origins `Z` and indicators `E`, the
number `∑_d E_d n_j^{(d)}` of reads of the consistent samples that come from isoform `j`.

Source: W. V. Li, A. Zhao, S. Zhang and J. J. Li, *MSIQ: Joint Modeling of Multiple RNA-seq Samples
for Accurate Isoform Quantification*, arXiv:1603.05915v3 (2017),
<https://doi.org/10.48550/arXiv.1603.05915>, Section 2.4 (the counts `n_j^{(d)}`) and Section 2.5
(the sum `∑_d E_d n_j^{(d)}` in `B_1`). -/
def pooledCounts (Z : p.Origins) (E : D → Bool) (j : Fin (n + 1)) : ℕ :=
  ∑ d, if E d then counts (Z d) j else 0

/-- **Collapsed likelihood.** For `λ`, origins `Z` and indicators `E`,
$$\prod_{d,i} h^{(d)}_{i, Z^{(d)}_i} \cdot \frac{B(\lambda + n^{E})}{B(\lambda)}
\cdot \prod_{d : E_d = 0} \frac{B(\lambda + n^{(d)})}{B(\lambda)},$$
where `n^E` are the pooled counts of the consistent samples and `n^{(d)}` the counts of sample
`d`. For nonnegative `h` and positive `λ`, `lintegral_jointWeight` shows that it times
`consistencyPrior E γ` is the integral of the joint density over the Dirichlet priors of `α` and
of the `β d`.

Source: W. V. Li, A. Zhao, S. Zhang and J. J. Li, *MSIQ: Joint Modeling of Multiple RNA-seq Samples
for Accurate Isoform Quantification*, arXiv:1603.05915v3 (2017),
<https://doi.org/10.48550/arXiv.1603.05915>, Section 2.5, the display that integrates out `τ`, with
the Dirichlet–multinomial marginal likelihoods in place of the Gamma-function quotients `B_1` and
`B_0^{(d)}`. -/
noncomputable def collapsedLik (lam : Fin (n + 1) → ℝ) (Z : p.Origins) (E : D → Bool) : ℝ :=
  p.readLik Z * marginalLik lam (p.pooledCounts Z E) *
    ∏ d, if E d then 1 else marginalLik lam (counts (Z d))

/-- **Collapsed joint probability.** `ReadData.collapsedLik` times `consistencyPrior E γ`: the
joint probability of the reads, `Z` and `E` given `γ` once `α` and every `β d` are integrated out
(`lintegral_jointWeight`). The source's joint probability also has the `Beta(a, b)` density of `γ`
as a factor, which does not depend on `Z` or `E`.

Source: W. V. Li, A. Zhao, S. Zhang and J. J. Li, *MSIQ: Joint Modeling of Multiple RNA-seq Samples
for Accurate Isoform Quantification*, arXiv:1603.05915v3 (2017),
<https://doi.org/10.48550/arXiv.1603.05915>, Section 2.5, the display that integrates out `τ`. -/
noncomputable def collapsedJoint (lam : Fin (n + 1) → ℝ) (Z : p.Origins) (E : D → Bool)
    (γ : ℝ) : ℝ :=
  p.collapsedLik lam Z E * consistencyPrior E γ

/-- **Joint density of the reads and the latent variables.** For origins `Z`, indicators `E` and
parameters `θ = ((α, β), γ)`,
$$\prod_{d,i} h^{(d)}_{i, Z^{(d)}_i}\, \tau^{(d)}_{Z^{(d)}_i} \cdot P(E \mid \gamma),
\qquad \tau = \text{`proportions E α β`},$$
in `[0, ∞]`: the product of `h` is read through `ENNReal.ofReal`, each factor `τ` through
`ENNReal.ofReal` as in `seqLikelihood`, and `P(E | γ)` through `ENNReal.ofReal`.

Source: W. V. Li, A. Zhao, S. Zhang and J. J. Li, *MSIQ: Joint Modeling of Multiple RNA-seq Samples
for Accurate Isoform Quantification*, arXiv:1603.05915v3 (2017),
<https://doi.org/10.48550/arXiv.1603.05915>, Section 2.4, the factors `P(R, Z | τ, E)` and
`P(E | γ)` of the joint probability. -/
noncomputable def jointWeight (Z : p.Origins) (E : D → Bool)
    (θ : ((Fin (n + 1) → ℝ) × (D → Fin (n + 1) → ℝ)) × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (p.readLik Z) * (∏ d, seqLikelihood (proportions E θ.1.1 θ.1.2 d) (Z d)) *
    ENNReal.ofReal (consistencyPrior E θ.2)

/-- **Evidence of the reads and the latent variables.** For `λ`, `a`, `b`, origins `Z` and
indicators `E`, the integral of `ReadData.jointWeight` over `paramPrior λ a b`, the probability
`P(R, Z, E | λ, a, b)`.

Source: W. V. Li, A. Zhao, S. Zhang and J. J. Li, *MSIQ: Joint Modeling of Multiple RNA-seq Samples
for Accurate Isoform Quantification*, arXiv:1603.05915v3 (2017),
<https://doi.org/10.48550/arXiv.1603.05915>, Section 2.4, the joint probability (2.2), integrated
over the priors of Section 2.3. -/
noncomputable def evidence (lam : Fin (n + 1) → ℝ) (a b : ℝ) (Z : p.Origins) (E : D → Bool) :
    ℝ≥0∞ :=
  ∫⁻ θ, p.jointWeight Z E θ ∂paramPrior lam a b

/-- **Posterior of the latent variables.** For `λ`, `a` and `b`, the posterior probability
`P(Z, E | R, λ, a, b)` of origins `Z` and indicators `E`: their evidence divided by the sum of
the evidences of all origins and indicators.

Source: W. V. Li, A. Zhao, S. Zhang and J. J. Li, *MSIQ: Joint Modeling of Multiple RNA-seq Samples
for Accurate Isoform Quantification*, arXiv:1603.05915v3 (2017),
<https://doi.org/10.48550/arXiv.1603.05915>, the supplementary information of the arXiv source,
"Proof of Lemma 2.1" (the posterior of `(E, Z, γ)`, here with `γ` integrated out). -/
noncomputable def latentPosterior [DecidableEq D] (lam : Fin (n + 1) → ℝ) (a b : ℝ)
    (Z : p.Origins) (E : D → Bool) : ℝ≥0∞ :=
  p.evidence lam a b Z E / ∑ s : p.Origins × (D → Bool), p.evidence lam a b s.1 s.2

/-- **Posterior mean of the shared proportions.** For `λ`, `a`, `b` and an isoform `j`,
$$\mathbb E(\alpha_j \mid R, \lambda, a, b) = \frac{\sum_{Z, E} \int \alpha_j\,
P(R, Z, E \mid \theta)\, d\pi(\theta)}{\sum_{Z, E} \int P(R, Z, E \mid \theta)\, d\pi(\theta)},$$
with `π = paramPrior λ a b`, `P(R, Z, E | θ) = ReadData.jointWeight Z E θ` and `α_j` read
through `ENNReal.ofReal` (`ae_paramPrior`: `α_j > 0` for `π`-almost every `θ` when every
`λ_j > 0`, `a > 0` and `b > 0`).

Source: W. V. Li, A. Zhao, S. Zhang and J. J. Li, *MSIQ: Joint Modeling of Multiple RNA-seq Samples
for Accurate Isoform Quantification*, arXiv:1603.05915v3 (2017),
<https://doi.org/10.48550/arXiv.1603.05915>, Section 2.6, Lemma 2.1, the posterior mean
`E(α | R, λ, a, b)`. -/
noncomputable def posteriorMean [DecidableEq D] (lam : Fin (n + 1) → ℝ) (a b : ℝ)
    (j : Fin (n + 1)) : ℝ≥0∞ :=
  (∑ s : p.Origins × (D → Bool),
      ∫⁻ θ, ENNReal.ofReal (θ.1.1 j) * p.jointWeight s.1 s.2 θ ∂paramPrior lam a b) /
    ∑ s : p.Origins × (D → Bool), p.evidence lam a b s.1 s.2

/-- **Odds of a consistency indicator.** For `λ`, origins `Z`, indicators `E`, a sample `d` and
`γ`,
$$\frac{\gamma}{1 - \gamma} \cdot \frac{M(n^{E, d \mapsto 1})}
{M(n^{E, d \mapsto 0})\, M(n^{(d)})},$$
where `M = marginalLik λ`, `n^{E, d ↦ b}` are the pooled counts of the consistent samples when
`E d` is set to `b`, and `n^{(d)}` are the counts of sample `d` alone.

Source: W. V. Li, A. Zhao, S. Zhang and J. J. Li, *MSIQ: Joint Modeling of Multiple RNA-seq Samples
for Accurate Isoform Quantification*, arXiv:1603.05915v3 (2017),
<https://doi.org/10.48550/arXiv.1603.05915>, Section 2.5, (2.3), the odds of `E_d` as the ratio of
the joint probabilities with `E_d = 1` and `E_d = 0`. -/
noncomputable def consistentOdds [DecidableEq D] (lam : Fin (n + 1) → ℝ) (Z : p.Origins)
    (E : D → Bool) (d : D) (γ : ℝ) : ℝ :=
  γ / (1 - γ) * (marginalLik lam (p.pooledCounts Z (Function.update E d true)) /
    (marginalLik lam (p.pooledCounts Z (Function.update E d false)) *
      marginalLik lam (counts (Z d))))

/-- **Full conditional of a consistency indicator.** For `λ`, origins `Z`, indicators `E`, a
sample `d` and `γ`, the probability that `E_d = 1` given everything else: the collapsed joint
probability with `E d` set to `true`, divided by the sum of those with `E d` set to `true` and to
`false`.

Source: W. V. Li, A. Zhao, S. Zhang and J. J. Li, *MSIQ: Joint Modeling of Multiple RNA-seq Samples
for Accurate Isoform Quantification*, arXiv:1603.05915v3 (2017),
<https://doi.org/10.48550/arXiv.1603.05915>, Section 2.5, (2.3). -/
noncomputable def consistentConditional [DecidableEq D] (lam : Fin (n + 1) → ℝ)
    (Z : p.Origins) (E : D → Bool) (d : D) (γ : ℝ) : ℝ :=
  p.collapsedJoint lam Z (Function.update E d true) γ /
    (p.collapsedJoint lam Z (Function.update E d true) γ +
      p.collapsedJoint lam Z (Function.update E d false) γ)

/-- **Reassigning the origin of one read.** The origins `Z` with read `i` of sample `d` assigned
to isoform `j` and every other read unchanged.

Source: W. V. Li, A. Zhao, S. Zhang and J. J. Li, *MSIQ: Joint Modeling of Multiple RNA-seq Samples
for Accurate Isoform Quantification*, arXiv:1603.05915v3 (2017),
<https://doi.org/10.48550/arXiv.1603.05915>, Section 2.5, the origins
`(Z_{-i}^{(-d)}, Z_i^{(d)} = j)` in (2.4). -/
def updateOrigin [DecidableEq D] (Z : p.Origins) (d : D) (i : Fin (p.reads d))
    (j : Fin (n + 1)) : p.Origins :=
  Function.update Z d (Function.update (Z d) i j)

/-- **Full conditional of a read origin.** For `λ`, origins `Z`, indicators `E`, `γ` and read `i`
of sample `d`, the probability `q_{i,j}^{(d)}` that the read comes from isoform `j` given
everything else: the collapsed joint probability with the read assigned to `j`, divided by the
sum of those with the read assigned to each isoform.

Source: W. V. Li, A. Zhao, S. Zhang and J. J. Li, *MSIQ: Joint Modeling of Multiple RNA-seq Samples
for Accurate Isoform Quantification*, arXiv:1603.05915v3 (2017),
<https://doi.org/10.48550/arXiv.1603.05915>, Section 2.5, (2.4). -/
noncomputable def originConditional [DecidableEq D] (lam : Fin (n + 1) → ℝ) (Z : p.Origins)
    (E : D → Bool) (γ : ℝ) (d : D) (i : Fin (p.reads d)) (j : Fin (n + 1)) : ℝ :=
  p.collapsedJoint lam (p.updateOrigin Z d i j) E γ /
    ∑ j', p.collapsedJoint lam (p.updateOrigin Z d i j') E γ

/-- **Consistent-group proportions of one Gibbs draw.** For `λ` and a draw `(Z, E)`,
$$\alpha_j = \frac{\lambda_j + \sum_d E_d\, n_j^{(d)}}{\sum_{j'} \lambda_{j'} + \sum_d E_d\, n_d},$$
which pools the reads of the consistent samples.

Source: W. V. Li, A. Zhao, S. Zhang and J. J. Li, *MSIQ: Joint Modeling of Multiple RNA-seq Samples
for Accurate Isoform Quantification*, arXiv:1603.05915v3 (2017),
<https://doi.org/10.48550/arXiv.1603.05915>, Section 2.6, (2.6). -/
noncomputable def consistentDraw (lam : Fin (n + 1) → ℝ) (Z : p.Origins) (E : D → Bool)
    (j : Fin (n + 1)) : ℝ :=
  (lam j + p.pooledCounts Z E j) / (∑ j', lam j' + ∑ d, if E d then (p.reads d : ℝ) else 0)

/-- **The MSIQ estimator.** For `λ`, draws `X t = (Z^{(t)}, E^{(t)})` and a number `T` of draws,
$$\hat\alpha^{\mathrm{MSIQ}}_j = \frac1T \sum_{t=1}^T \alpha^{(t)}_j,$$
with `α^{(t)} = ReadData.consistentDraw λ Z^{(t)} E^{(t)}`, and `0` for `T = 0`.

Source: W. V. Li, A. Zhao, S. Zhang and J. J. Li, *MSIQ: Joint Modeling of Multiple RNA-seq Samples
for Accurate Isoform Quantification*, arXiv:1603.05915v3 (2017),
<https://doi.org/10.48550/arXiv.1603.05915>, Section 2.6, the estimator `α̂^MSIQ`. -/
noncomputable def msiqEstimator (lam : Fin (n + 1) → ℝ) (X : ℕ → p.Origins × (D → Bool))
    (T : ℕ) (j : Fin (n + 1)) : ℝ :=
  1 / T * ∑ t ∈ Icc 1 T, p.consistentDraw lam (X t).1 (X t).2 j

end ReadData

/-! ### Prior and likelihood -/

section Prior

variable {D : Type*} {n : ℕ}

/-- **Isoform proportions as a mixture.** For indicators `E`, proportions `α` and `β`, a sample `d`
and an isoform `j`, writing `e = 1` if `E d` and `e = 0` otherwise,
$$\tau^{(d)}_j = e\,\alpha_j + (1 - e)\,\beta^{(d)}_j.$$

Source: W. V. Li, A. Zhao, S. Zhang and J. J. Li, *MSIQ: Joint Modeling of Multiple RNA-seq Samples
for Accurate Isoform Quantification*, arXiv:1603.05915v3 (2017),
<https://doi.org/10.48550/arXiv.1603.05915>, Section 2.3, the display for `τ^{(d)}`. -/
theorem proportions_apply (E : D → Bool) (α : Fin (n + 1) → ℝ) (β : D → Fin (n + 1) → ℝ)
    (d : D) (j : Fin (n + 1)) :
    proportions E α β d j =
      (if E d then 1 else 0) * α j + (1 - if E d then 1 else 0) * β d j := by
  unfold proportions
  cases E d <;> simp

variable [Fintype D]

/-- **The consistent and the other samples make up all samples.** For indicators `E`,
`numConsistent E + numInconsistent E` is the number of samples.

Source: W. V. Li, A. Zhao, S. Zhang and J. J. Li, *MSIQ: Joint Modeling of Multiple RNA-seq Samples
for Accurate Isoform Quantification*, arXiv:1603.05915v3 (2017),
<https://doi.org/10.48550/arXiv.1603.05915>, Section 2.5, the counts `∑_d E_d` and `D - ∑_d E_d` in
(2.5). -/
theorem numConsistent_add_numInconsistent (E : D → Bool) :
    numConsistent E + numInconsistent E = Fintype.card D := by
  unfold numConsistent numInconsistent
  have h := Finset.card_filter_add_card_filter_not (s := (univ : Finset D))
    (fun d ↦ E d = true)
  simpa using h

/-- **Prior of the indicators in closed form.** For indicators `E` and every real `γ`,
$$P(E \mid \gamma) = \gamma^{\sum_d E_d} (1 - \gamma)^{D - \sum_d E_d}.$$

Source: W. V. Li, A. Zhao, S. Zhang and J. J. Li, *MSIQ: Joint Modeling of Multiple RNA-seq Samples
for Accurate Isoform Quantification*, arXiv:1603.05915v3 (2017),
<https://doi.org/10.48550/arXiv.1603.05915>, Section 2.4, the display for `P(E | γ)`. -/
theorem consistencyPrior_eq (E : D → Bool) (γ : ℝ) :
    consistencyPrior E γ = γ ^ numConsistent E * (1 - γ) ^ numInconsistent E := by
  unfold consistencyPrior numConsistent numInconsistent
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  simp

/-- **The prior of the indicators sums to one.** For every real `γ`, the sum of
`consistencyPrior E γ` over all indicators `E : D → Bool` is `1`.

Source: W. V. Li, A. Zhao, S. Zhang and J. J. Li, *MSIQ: Joint Modeling of Multiple RNA-seq Samples
for Accurate Isoform Quantification*, arXiv:1603.05915v3 (2017),
<https://doi.org/10.48550/arXiv.1603.05915>, Section 2.3, `E_d | γ ∼ Bernoulli(γ)`. -/
theorem sum_consistencyPrior [DecidableEq D] (γ : ℝ) :
    ∑ E : D → Bool, consistencyPrior E γ = 1 := by
  unfold consistencyPrior
  rw [← Fintype.prod_sum fun (_ : D) (e : Bool) ↦ if e then γ else 1 - γ]
  simp

/-- **Positivity of the marginal likelihood.** If `λ_j > 0` for every `j`, then
`marginalLik λ k > 0` for all counts `k`.

Source: W. V. Li, A. Zhao, S. Zhang and J. J. Li, *MSIQ: Joint Modeling of Multiple RNA-seq Samples
for Accurate Isoform Quantification*, arXiv:1603.05915v3 (2017),
<https://doi.org/10.48550/arXiv.1603.05915>, Section 2.5, the Dirichlet integral `B(λ)` for
`λ_j > 0`. -/
theorem marginalLik_pos {lam : Fin (n + 1) → ℝ} (hlam : ∀ j, 0 < lam j)
    (k : Fin (n + 1) → ℕ) : 0 < marginalLik lam k :=
  div_pos (multiBeta_pos (fun j ↦ by have := hlam j; positivity) (Nat.succ_ne_zero n))
    (multiBeta_pos hlam (Nat.succ_ne_zero n))

private theorem lintegral_prod_pow_dirichletMeasure {lam : Fin (n + 1) → ℝ}
    (hlam : ∀ j, 0 < lam j) (k : Fin (n + 1) → ℕ) :
    ∫⁻ θ, ∏ j, ENNReal.ofReal (θ j) ^ k j ∂dirichletMeasure lam =
      ENNReal.ofReal (marginalLik lam k) := by
  have : IsProbabilityMeasure (dirichletMeasure fun j ↦ lam j + k j) :=
    isProbabilityMeasure_dirichletMeasure fun j ↦ by have := hlam j; positivity
  have h := congrArg (fun μ : Measure (Fin (n + 1) → ℝ) ↦ μ Set.univ)
    (withDensity_prod_pow_dirichletMeasure hlam k)
  simp only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, smul_apply,
    measure_univ, smul_eq_mul, mul_one] at h
  rw [h, marginalLik]

/-- **The marginal likelihood is a prior predictive probability.** If `λ_j > 0` for every `j`,
then for every sequence `s` of `N` labels with counts `n(s)`,
$$\frac{B(\lambda + n(s))}{B(\lambda)} = P(s),$$
the probability of `s` when the label probabilities are drawn from `Dir(λ)` and the `N` labels
are then drawn independently from them (`categoricalSeqKernel n N ∘ₘ dirichletMeasure λ`).

Source: W. V. Li, A. Zhao, S. Zhang and J. J. Li, *MSIQ: Joint Modeling of Multiple RNA-seq Samples
for Accurate Isoform Quantification*, arXiv:1603.05915v3 (2017),
<https://doi.org/10.48550/arXiv.1603.05915>, Section 2.5, the Dirichlet integral used to integrate
out `τ`. -/
theorem ofReal_marginalLik {lam : Fin (n + 1) → ℝ} (hlam : ∀ j, 0 < lam j) {N : ℕ}
    (s : Fin N → Fin (n + 1)) :
    ENNReal.ofReal (marginalLik lam (counts s)) =
      (categoricalSeqKernel n N ∘ₘ dirichletMeasure lam) {s} := by
  have : IsProbabilityMeasure (dirichletMeasure fun j ↦ lam j + counts s j) :=
    isProbabilityMeasure_dirichletMeasure fun j ↦ by have := hlam j; positivity
  rw [← withDensity_univ_eq_comp, withDensity_categoricalSeqKernel hlam, smul_apply,
    measure_univ, smul_eq_mul, mul_one, marginalLik]

private theorem lintegral_ofReal_mul_prod_pow {lam : Fin (n + 1) → ℝ} (hlam : ∀ j, 0 < lam j)
    (k : Fin (n + 1) → ℕ) (j : Fin (n + 1)) :
    ∫⁻ θ, ENNReal.ofReal (θ j) * ∏ j', ENNReal.ofReal (θ j') ^ k j' ∂dirichletMeasure lam =
      ENNReal.ofReal (marginalLik lam k) *
        ENNReal.ofReal ((lam j + k j) / ∑ j', (lam j' + k j')) := by
  have hm : Measurable fun θ : Fin (n + 1) → ℝ ↦ ENNReal.ofReal (θ j) :=
    ENNReal.measurable_ofReal.comp (measurable_pi_apply j)
  calc ∫⁻ θ, ENNReal.ofReal (θ j) * ∏ j', ENNReal.ofReal (θ j') ^ k j' ∂dirichletMeasure lam
      = ∫⁻ θ, ENNReal.ofReal (θ j) ∂(dirichletMeasure lam).withDensity
          (fun θ ↦ ∏ j', ENNReal.ofReal (θ j') ^ k j') := by
        rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_prod_ofReal_pow k) hm]
        simp only [Pi.mul_apply, mul_comm]
    _ = _ := by
        rw [withDensity_prod_pow_dirichletMeasure hlam k, lintegral_smul_measure,
          lintegral_dirichletMeasure_apply (fun j' ↦ by have := hlam j'; positivity), smul_eq_mul,
          marginalLik]

/-- **The prior draws proportion vectors.** If `λ_j > 0` for every `j`, `a > 0` and `b > 0`, then
for `paramPrior λ a b`-almost every parameter `((α, β), γ)`, `α` and every `β d` have positive
entries summing to `1`.

Source: W. V. Li, A. Zhao, S. Zhang and J. J. Li, *MSIQ: Joint Modeling of Multiple RNA-seq Samples
for Accurate Isoform Quantification*, arXiv:1603.05915v3 (2017),
<https://doi.org/10.48550/arXiv.1603.05915>, Section 2.3, the proportion vectors `α` and `β^{(d)}`
with entries summing to `1`. -/
theorem ae_paramPrior {lam : Fin (n + 1) → ℝ} (hlam : ∀ j, 0 < lam j) {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) :
    ∀ᵐ θ ∂paramPrior (D := D) lam a b, ((∀ j, 0 < θ.1.1 j) ∧ ∑ j, θ.1.1 j = 1) ∧
      ∀ d, (∀ j, 0 < θ.1.2 d j) ∧ ∑ j, θ.1.2 d j = 1 := by
  have : IsProbabilityMeasure (dirichletMeasure lam) := isProbabilityMeasure_dirichletMeasure hlam
  have : IsProbabilityMeasure (betaMeasure a b) := isProbabilityMeasureBeta ha hb
  have hα : ∀ᵐ x ∂(dirichletMeasure lam).prod (Measure.pi fun _ : D ↦ dirichletMeasure lam),
      (∀ j, 0 < x.1 j) ∧ ∑ j, x.1 j = 1 :=
    Measure.quasiMeasurePreserving_fst.ae (ae_dirichletMeasure lam)
  have hβ : ∀ᵐ x ∂(dirichletMeasure lam).prod (Measure.pi fun _ : D ↦ dirichletMeasure lam),
      ∀ d, (∀ j, 0 < x.2 d j) ∧ ∑ j, x.2 d j = 1 :=
    Measure.quasiMeasurePreserving_snd.ae
      (Measure.ae_pi_le_pi (Filter.eventually_pi fun _ ↦ ae_dirichletMeasure lam))
  exact Measure.quasiMeasurePreserving_fst.ae (hα.and hβ)

end Prior

namespace ReadData

variable {D : Type*} [Fintype D] {n : ℕ} (p : ReadData D n)

/-- **The pooled counts add up to the reads of the consistent samples.** For origins `Z` and
indicators `E`, `∑_j ∑_d E_d n_j^{(d)} = ∑_d E_d n_d`.

Source: W. V. Li, A. Zhao, S. Zhang and J. J. Li, *MSIQ: Joint Modeling of Multiple RNA-seq Samples
for Accurate Isoform Quantification*, arXiv:1603.05915v3 (2017),
<https://doi.org/10.48550/arXiv.1603.05915>, Section 2.6, the denominator of (2.6). -/
theorem sum_pooledCounts (Z : p.Origins) (E : D → Bool) :
    ∑ j, p.pooledCounts Z E j = ∑ d, if E d then p.reads d else 0 := by
  unfold pooledCounts
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  split_ifs <;> simp [sum_counts]

/-- **The complete-data likelihood depends on the origins through the counts.** For sample
proportions `τ` and origins `Z`,
$$P(R, Z \mid \tau) = \prod_{d,i} h^{(d)}_{i, Z^{(d)}_i} \cdot \prod_d \prod_j
\left(\tau^{(d)}_j\right)^{n_j^{(d)}}.$$

Source: W. V. Li, A. Zhao, S. Zhang and J. J. Li, *MSIQ: Joint Modeling of Multiple RNA-seq Samples
for Accurate Isoform Quantification*, arXiv:1603.05915v3 (2017),
<https://doi.org/10.48550/arXiv.1603.05915>, Section 2.4, (2.2). -/
theorem completeLik_eq (τ : D → Fin (n + 1) → ℝ) (Z : p.Origins) :
    p.completeLik τ Z = p.readLik Z * ∏ d, ∏ j, τ d j ^ counts (Z d) j := by
  unfold completeLik readLik
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun d _ ↦ ?_
  rw [Finset.prod_mul_distrib]
  congr 1
  exact Fintype.prod_comp_eq_prod_pow (Z d) (τ d)

/-- **The joint density at nonnegative proportions.** If `h_{i,j}^{(d)} ≥ 0` for all `d`, `i`,
`j`, and the proportions `τ = proportions E α β` of `θ = ((α, β), γ)` are nonnegative, then
`ReadData.jointWeight Z E θ` is `ENNReal.ofReal` of
`ReadData.completeLik τ Z * consistencyPrior E γ`.

Source: W. V. Li, A. Zhao, S. Zhang and J. J. Li, *MSIQ: Joint Modeling of Multiple RNA-seq Samples
for Accurate Isoform Quantification*, arXiv:1603.05915v3 (2017),
<https://doi.org/10.48550/arXiv.1603.05915>, Section 2.4, the factors `P(R, Z | τ, E)` and
`P(E | γ)`. -/
theorem jointWeight_eq_ofReal (hlik : ∀ d i j, 0 ≤ p.lik d i j) (Z : p.Origins) (E : D → Bool)
    {θ : ((Fin (n + 1) → ℝ) × (D → Fin (n + 1) → ℝ)) × ℝ}
    (hτ : ∀ d j, 0 ≤ proportions E θ.1.1 θ.1.2 d j) :
    p.jointWeight Z E θ =
      ENNReal.ofReal (p.completeLik (proportions E θ.1.1 θ.1.2) Z * consistencyPrior E θ.2) := by
  have hrl : 0 ≤ p.readLik Z :=
    Finset.prod_nonneg fun d _ ↦ Finset.prod_nonneg fun i _ ↦ hlik d i _
  have hτp : 0 ≤ ∏ d, ∏ j, proportions E θ.1.1 θ.1.2 d j ^ counts (Z d) j :=
    Finset.prod_nonneg fun d _ ↦ Finset.prod_nonneg fun j _ ↦ pow_nonneg (hτ d j) _
  unfold jointWeight
  rw [p.completeLik_eq, ENNReal.ofReal_mul (mul_nonneg hrl hτp), ENNReal.ofReal_mul hrl,
    ENNReal.ofReal_prod_of_nonneg fun d _ ↦ Finset.prod_nonneg fun j _ ↦ pow_nonneg (hτ d j) _]
  congr 2
  refine Finset.prod_congr rfl fun d _ ↦ ?_
  rw [seqLikelihood_eq_prod_pow, ENNReal.ofReal_prod_of_nonneg fun j _ ↦ pow_nonneg (hτ d j) _]
  exact Finset.prod_congr rfl fun j _ ↦ (ENNReal.ofReal_pow (hτ d j) _).symm

private theorem prod_seqLikelihood_proportions (Z : p.Origins) (E : D → Bool)
    (α : Fin (n + 1) → ℝ) (β : D → Fin (n + 1) → ℝ) :
    ∏ d, seqLikelihood (proportions E α β d) (Z d) =
      (∏ j, ENNReal.ofReal (α j) ^ p.pooledCounts Z E j) *
        ∏ d, if E d then 1 else ∏ j, ENNReal.ofReal (β d j) ^ counts (Z d) j := by
  simp_rw [seqLikelihood_eq_prod_pow]
  have h : ∀ d, ∏ j, ENNReal.ofReal (proportions E α β d j) ^ counts (Z d) j =
      (∏ j, ENNReal.ofReal (α j) ^ (if E d then counts (Z d) j else 0)) *
        (if E d then 1 else ∏ j, ENNReal.ofReal (β d j) ^ counts (Z d) j) := fun d ↦ by
    unfold proportions
    cases E d <;> simp
  rw [Finset.prod_congr rfl fun d _ ↦ h d, Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [pooledCounts, Finset.prod_pow_eq_pow_sum]

omit [Fintype D] in
private theorem measurable_inconsistentFactor (Z : p.Origins) (E : D → Bool) (d : D) :
    Measurable fun β : Fin (n + 1) → ℝ ↦
      if E d then (1 : ℝ≥0∞) else ∏ j, ENNReal.ofReal (β j) ^ counts (Z d) j := by
  by_cases h : E d
  · simp [h]
  · simpa [h] using measurable_prod_ofReal_pow (counts (Z d))

private theorem lintegral_inconsistent {lam : Fin (n + 1) → ℝ} (hlam : ∀ j, 0 < lam j)
    (Z : p.Origins) (E : D → Bool) :
    ∫⁻ β, (∏ d, if E d then 1 else ∏ j, ENNReal.ofReal (β d j) ^ counts (Z d) j)
        ∂Measure.pi (fun _ : D ↦ dirichletMeasure lam) =
      ∏ d, if E d then 1 else ENNReal.ofReal (marginalLik lam (counts (Z d))) := by
  have : IsProbabilityMeasure (dirichletMeasure lam) := isProbabilityMeasure_dirichletMeasure hlam
  have hind := iIndepFun_pi (μ := fun _ : D ↦ dirichletMeasure lam)
    (X := fun d β ↦ if E d then (1 : ℝ≥0∞) else ∏ j, ENNReal.ofReal (β j) ^ counts (Z d) j)
    fun d ↦ (p.measurable_inconsistentFactor Z E d).aemeasurable
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun univ _ hind
    fun d ↦ (p.measurable_inconsistentFactor Z E d).comp (measurable_pi_apply d)]
  refine Finset.prod_congr rfl fun d _ ↦ ?_
  rw [(measurePreserving_eval (fun _ : D ↦ dirichletMeasure lam) d).lintegral_comp
    (p.measurable_inconsistentFactor Z E d)]
  by_cases h : E d
  · simp [h]
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    exact lintegral_prod_pow_dirichletMeasure hlam _

end ReadData

namespace ReadData

variable {D : Type*} [Fintype D] {n : ℕ} (p : ReadData D n)

private theorem measurable_prod_seqLikelihood (Z : p.Origins) (E : D → Bool) :
    Measurable fun x : (Fin (n + 1) → ℝ) × (D → Fin (n + 1) → ℝ) ↦
      ∏ d, seqLikelihood (proportions E x.1 x.2 d) (Z d) := by
  refine Finset.measurable_prod _ fun d _ ↦ ?_
  refine (measurable_seqLikelihood (Z d)).comp ?_
  unfold proportions
  by_cases h : E d
  · simp only [h, ↓reduceIte]
    exact measurable_fst
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    exact (measurable_pi_apply d).comp measurable_snd

private theorem measurable_consistencyPrior (E : D → Bool) :
    Measurable fun γ : ℝ ↦ ENNReal.ofReal (consistencyPrior E γ) := by
  simp_rw [consistencyPrior_eq]
  fun_prop

private theorem lintegral_consistencyPrior {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (E : D → Bool) :
    ∫⁻ γ, ENNReal.ofReal (consistencyPrior E γ) ∂betaMeasure a b =
      ENNReal.ofReal (beta (a + numConsistent E) (b + numInconsistent E) / beta a b) := by
  have hm : ∀ a b : ℝ, Measurable (betaPDF a b) := fun a b ↦
    (measurable_betaPDFReal a b).ennreal_ofReal
  rw [betaMeasure,
    lintegral_withDensity_eq_lintegral_mul _ (hm a b) (measurable_consistencyPrior E)]
  have hpt : ∀ γ, (betaPDF a b * fun γ ↦ ENNReal.ofReal (consistencyPrior E γ)) γ =
      ENNReal.ofReal (beta (a + numConsistent E) (b + numInconsistent E) / beta a b) *
        betaPDF (a + numConsistent E) (b + numInconsistent E) γ := fun γ ↦ by
    have hr : 0 ≤ beta (a + numConsistent E) (b + numInconsistent E) / beta a b :=
      div_nonneg (beta_pos (by positivity) (by positivity)).le (beta_pos ha hb).le
    rw [Pi.mul_apply, betaPDF, betaPDF, ← ENNReal.ofReal_mul (betaPDFReal_nonneg ha hb γ),
      ← ENNReal.ofReal_mul hr, consistencyPrior_eq, betaPDFReal_mul_pow ha hb]
  simp_rw [hpt]
  rw [lintegral_const_mul _ (hm _ _), lintegral_betaPDF_eq_one (by positivity) (by positivity),
    mul_one]

private theorem lintegral_paramPrior_mul {lam : Fin (n + 1) → ℝ} (hlam : ∀ j, 0 < lam j)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (F : (Fin (n + 1) → ℝ) → ℝ≥0∞) (hF : Measurable F)
    (Z : p.Origins) (E : D → Bool) :
    ∫⁻ θ, F θ.1.1 * p.jointWeight Z E θ ∂paramPrior lam a b =
      ENNReal.ofReal (p.readLik Z) *
        (∫⁻ α, F α * ∏ j, ENNReal.ofReal (α j) ^ p.pooledCounts Z E j ∂dirichletMeasure lam) *
        (∏ d, if E d then 1 else ENNReal.ofReal (marginalLik lam (counts (Z d)))) *
        ENNReal.ofReal (beta (a + numConsistent E) (b + numInconsistent E) / beta a b) := by
  have : IsProbabilityMeasure (dirichletMeasure lam) := isProbabilityMeasure_dirichletMeasure hlam
  have : IsProbabilityMeasure (betaMeasure a b) := isProbabilityMeasureBeta ha hb
  set G : (D → Fin (n + 1) → ℝ) → ℝ≥0∞ :=
    fun β ↦ ∏ d, if E d then 1 else ∏ j, ENNReal.ofReal (β d j) ^ counts (Z d) j with hG
  set H : (Fin (n + 1) → ℝ) → ℝ≥0∞ :=
    fun α ↦ F α * ∏ j, ENNReal.ofReal (α j) ^ p.pooledCounts Z E j with hH
  have hGm : Measurable G := Finset.measurable_prod _ fun d _ ↦
    (p.measurable_inconsistentFactor Z E d).comp (measurable_pi_apply d)
  have hHm : Measurable H := hF.mul (measurable_prod_ofReal_pow _)
  have hpt : ∀ θ : ((Fin (n + 1) → ℝ) × (D → Fin (n + 1) → ℝ)) × ℝ,
      F θ.1.1 * p.jointWeight Z E θ =
        (ENNReal.ofReal (p.readLik Z) * (H θ.1.1 * G θ.1.2)) *
          ENNReal.ofReal (consistencyPrior E θ.2) := fun θ ↦ by
    simp only [jointWeight, p.prod_seqLikelihood_proportions, hG, hH]
    ring
  simp_rw [hpt]
  have hHG0 : Measurable fun x : (Fin (n + 1) → ℝ) × (D → Fin (n + 1) → ℝ) ↦ H x.1 * G x.2 :=
    (hHm.comp measurable_fst).mul (hGm.comp measurable_snd)
  have hHG : Measurable fun x : (Fin (n + 1) → ℝ) × (D → Fin (n + 1) → ℝ) ↦
      ENNReal.ofReal (p.readLik Z) * (H x.1 * G x.2) := hHG0.const_mul _
  have hprod := lintegral_prod_mul
    (μ := (dirichletMeasure lam).prod (Measure.pi fun _ : D ↦ dirichletMeasure lam))
    (ν := betaMeasure a b) hHG.aemeasurable (measurable_consistencyPrior E).aemeasurable
  rw [paramPrior, hprod, lintegral_const_mul _ hHG0,
    lintegral_prod_mul hHm.aemeasurable hGm.aemeasurable,
    p.lintegral_inconsistent hlam, lintegral_consistencyPrior ha hb]
  ring

private theorem ofReal_collapsedLik {lam : Fin (n + 1) → ℝ} (hlam : ∀ j, 0 < lam j)
    (hlik : ∀ d i j, 0 ≤ p.lik d i j) (Z : p.Origins) (E : D → Bool) :
    ENNReal.ofReal (p.collapsedLik lam Z E) =
      ENNReal.ofReal (p.readLik Z) * ENNReal.ofReal (marginalLik lam (p.pooledCounts Z E)) *
        ∏ d, if E d then 1 else ENNReal.ofReal (marginalLik lam (counts (Z d))) := by
  have hrl : 0 ≤ p.readLik Z :=
    Finset.prod_nonneg fun d _ ↦ Finset.prod_nonneg fun i _ ↦ hlik d i _
  have hfac : ∀ d, 0 ≤ (if E d then 1 else marginalLik lam (counts (Z d))) := fun d ↦ by
    split_ifs
    exacts [zero_le_one, (marginalLik_pos hlam _).le]
  rw [collapsedLik, ENNReal.ofReal_mul (mul_nonneg hrl (marginalLik_pos hlam _).le),
    ENNReal.ofReal_mul hrl, ENNReal.ofReal_prod_of_nonneg fun d _ ↦ hfac d]
  congr 1
  refine Finset.prod_congr rfl fun d _ ↦ ?_
  split_ifs <;> simp

/-- **The collapsed likelihood is nonnegative.** If `λ_j > 0` for every `j` and
`h_{i,j}^{(d)} ≥ 0` for all `d`, `i`, `j`, then `ReadData.collapsedLik λ Z E ≥ 0`.

Source: W. V. Li, A. Zhao, S. Zhang and J. J. Li, *MSIQ: Joint Modeling of Multiple RNA-seq Samples
for Accurate Isoform Quantification*, arXiv:1603.05915v3 (2017),
<https://doi.org/10.48550/arXiv.1603.05915>, Section 2.5, the display that integrates out `τ`. -/
theorem collapsedLik_nonneg {lam : Fin (n + 1) → ℝ} (hlam : ∀ j, 0 < lam j)
    (hlik : ∀ d i j, 0 ≤ p.lik d i j) (Z : p.Origins) (E : D → Bool) :
    0 ≤ p.collapsedLik lam Z E := by
  refine mul_nonneg (mul_nonneg (Finset.prod_nonneg fun d _ ↦ Finset.prod_nonneg fun i _ ↦
    hlik d i _) (marginalLik_pos hlam _).le) (Finset.prod_nonneg fun d _ ↦ ?_)
  split_ifs
  exacts [zero_le_one, (marginalLik_pos hlam _).le]

/-- **Integrating out the proportions.** If `λ_j > 0` for every `j` and `h_{i,j}^{(d)} ≥ 0` for
all `d`, `i`, `j`, then for origins `Z`, indicators `E` and every real `γ`, the integral of
`ReadData.jointWeight Z E ((α, β), γ)` over `α ∼ Dir(λ)` and independent `β d ∼ Dir(λ)` is
`ENNReal.ofReal (ReadData.collapsedJoint λ Z E γ)`.

Source: W. V. Li, A. Zhao, S. Zhang and J. J. Li, *MSIQ: Joint Modeling of Multiple RNA-seq Samples
for Accurate Isoform Quantification*, arXiv:1603.05915v3 (2017),
<https://doi.org/10.48550/arXiv.1603.05915>, Section 2.5, the Dirichlet integral and the display
that integrates out `τ`. -/
theorem lintegral_jointWeight {lam : Fin (n + 1) → ℝ} (hlam : ∀ j, 0 < lam j)
    (hlik : ∀ d i j, 0 ≤ p.lik d i j) (Z : p.Origins) (E : D → Bool) (γ : ℝ) :
    ∫⁻ x, p.jointWeight Z E (x, γ)
        ∂(dirichletMeasure lam).prod (Measure.pi fun _ : D ↦ dirichletMeasure lam) =
      ENNReal.ofReal (p.collapsedJoint lam Z E γ) := by
  have : IsProbabilityMeasure (dirichletMeasure lam) := isProbabilityMeasure_dirichletMeasure hlam
  have hGm : Measurable fun β : D → Fin (n + 1) → ℝ ↦
      ∏ d, if E d then 1 else ∏ j, ENNReal.ofReal (β d j) ^ counts (Z d) j :=
    Finset.measurable_prod _ fun d _ ↦
      (p.measurable_inconsistentFactor Z E d).comp (measurable_pi_apply d)
  simp only [jointWeight]
  rw [lintegral_mul_const _ ((p.measurable_prod_seqLikelihood Z E).const_mul _),
    lintegral_const_mul _ (p.measurable_prod_seqLikelihood Z E)]
  simp_rw [p.prod_seqLikelihood_proportions]
  rw [lintegral_prod_mul (measurable_prod_ofReal_pow _).aemeasurable hGm.aemeasurable,
    lintegral_prod_pow_dirichletMeasure hlam, p.lintegral_inconsistent hlam, collapsedJoint,
    ENNReal.ofReal_mul (p.collapsedLik_nonneg hlam hlik Z E), p.ofReal_collapsedLik hlam hlik]
  ring

/-- **Evidence in closed form.** If `λ_j > 0` for every `j`, `h_{i,j}^{(d)} ≥ 0` for all `d`, `i`,
`j`, `a > 0` and `b > 0`, then
$$P(R, Z, E \mid \lambda, a, b) = \text{`collapsedLik λ Z E`} \cdot
\frac{B(a + \sum_d E_d,\ b + D - \sum_d E_d)}{B(a, b)}.$$

Source: W. V. Li, A. Zhao, S. Zhang and J. J. Li, *MSIQ: Joint Modeling of Multiple RNA-seq Samples
for Accurate Isoform Quantification*, arXiv:1603.05915v3 (2017),
<https://doi.org/10.48550/arXiv.1603.05915>, Section 2.5, the display that integrates out `τ`, and
Section 2.3, `γ ∼ Beta(a, b)`. -/
theorem evidence_eq {lam : Fin (n + 1) → ℝ} (hlam : ∀ j, 0 < lam j)
    (hlik : ∀ d i j, 0 ≤ p.lik d i j) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (Z : p.Origins)
    (E : D → Bool) :
    p.evidence lam a b Z E = ENNReal.ofReal (p.collapsedLik lam Z E *
      (beta (a + numConsistent E) (b + numInconsistent E) / beta a b)) := by
  have h := p.lintegral_paramPrior_mul hlam ha hb (fun _ ↦ 1) measurable_const Z E
  simp only [one_mul] at h
  rw [evidence, h, lintegral_prod_pow_dirichletMeasure hlam,
    ENNReal.ofReal_mul (p.collapsedLik_nonneg hlam hlik Z E), p.ofReal_collapsedLik hlam hlik]

/-- **One draw's proportions are a conditional posterior mean.** If `λ_j > 0` for every `j`,
`h_{i,j}^{(d)} ≥ 0` for all `d`, `i`, `j`, `a > 0` and `b > 0`, then for origins `Z`,
indicators `E` and an isoform `j`,
$$\int \alpha_j\, P(R, Z, E \mid \theta)\, d\pi(\theta) = \alpha^{(Z, E)}_j \cdot
P(R, Z, E \mid \lambda, a, b),$$
with `π = paramPrior λ a b`, `α_j` read through `ENNReal.ofReal` and
`α^{(Z, E)} = ReadData.consistentDraw λ Z E`: the posterior mean of `α_j` given `Z` and `E` is
`α^{(Z, E)}_j` whenever the evidence of `Z` and `E` is positive.

Source: W. V. Li, A. Zhao, S. Zhang and J. J. Li, *MSIQ: Joint Modeling of Multiple RNA-seq Samples
for Accurate Isoform Quantification*, arXiv:1603.05915v3 (2017),
<https://doi.org/10.48550/arXiv.1603.05915>, the supplementary information of the arXiv source,
"Proof of Lemma 2.1" (`E(α_j | Z, E, R, λ, a, b) = g_j(X)`) and Section 2.6, (2.6). -/
theorem lintegral_ofReal_mul_jointWeight {lam : Fin (n + 1) → ℝ} (hlam : ∀ j, 0 < lam j)
    (hlik : ∀ d i j, 0 ≤ p.lik d i j) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (Z : p.Origins)
    (E : D → Bool) (j : Fin (n + 1)) :
    ∫⁻ θ, ENNReal.ofReal (θ.1.1 j) * p.jointWeight Z E θ ∂paramPrior lam a b =
      ENNReal.ofReal (p.consistentDraw lam Z E j) * p.evidence lam a b Z E := by
  rw [p.lintegral_paramPrior_mul hlam ha hb (fun α ↦ ENNReal.ofReal (α j))
    (ENNReal.measurable_ofReal.comp (measurable_pi_apply j)) Z E,
    lintegral_ofReal_mul_prod_pow hlam, p.evidence_eq hlam hlik ha hb,
    ENNReal.ofReal_mul (p.collapsedLik_nonneg hlam hlik Z E), p.ofReal_collapsedLik hlam hlik]
  have hd : (lam j + p.pooledCounts Z E j) / ∑ j', (lam j' + p.pooledCounts Z E j') =
      p.consistentDraw lam Z E j := by
    rw [consistentDraw, Finset.sum_add_distrib]
    congr 2
    exact_mod_cast p.sum_pooledCounts Z E
  rw [hd]
  ring

/-- **Full conditional of the group probability.** If `λ_j > 0` for every `j`,
`h_{i,j}^{(d)} ≥ 0` for all `d`, `i`, `j`, `a > 0` and `b > 0`, then for origins `Z` and
indicators `E`, the measure `Beta(a, b)` weighted by `γ ↦ ReadData.collapsedJoint λ Z E γ` is
`c · Beta(∑_d E_d + a, D - ∑_d E_d + b)` with
`c = collapsedLik λ Z E · B(a + ∑_d E_d, b + D - ∑_d E_d) / B(a, b)`, so when `c > 0` the
conditional law of `γ` given `Z` and `E` is `Beta(∑_d E_d + a, D - ∑_d E_d + b)`.

Source: W. V. Li, A. Zhao, S. Zhang and J. J. Li, *MSIQ: Joint Modeling of Multiple RNA-seq Samples
for Accurate Isoform Quantification*, arXiv:1603.05915v3 (2017),
<https://doi.org/10.48550/arXiv.1603.05915>, Section 2.5, (2.5). -/
theorem withDensity_collapsedJoint {lam : Fin (n + 1) → ℝ} (hlam : ∀ j, 0 < lam j)
    (hlik : ∀ d i j, 0 ≤ p.lik d i j) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (Z : p.Origins)
    (E : D → Bool) :
    (betaMeasure a b).withDensity (fun γ ↦ ENNReal.ofReal (p.collapsedJoint lam Z E γ)) =
      ENNReal.ofReal (p.collapsedLik lam Z E *
          (beta (a + numConsistent E) (b + numInconsistent E) / beta a b)) •
        betaMeasure (numConsistent E + a) (Fintype.card D - numConsistent E + b) := by
  have hc : (Fintype.card D : ℝ) - numConsistent E = numInconsistent E := by
    rw [← numConsistent_add_numInconsistent E]
    push_cast
    ring
  have hr : 0 ≤ beta (a + numConsistent E) (b + numInconsistent E) / beta a b :=
    div_nonneg (beta_pos (by positivity) (by positivity)).le (beta_pos ha hb).le
  have hCL := p.collapsedLik_nonneg hlam hlik Z E
  have hm : ∀ a b : ℝ, Measurable (betaPDF a b) := fun a b ↦
    (measurable_betaPDFReal a b).ennreal_ofReal
  rw [hc, betaMeasure, betaMeasure, ← withDensity_mul _ (hm a b)
    (by simp_rw [collapsedJoint, consistencyPrior_eq]; fun_prop), ← withDensity_smul _ (hm _ _)]
  congr 1
  funext γ
  rw [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, betaPDF, betaPDF,
    ← ENNReal.ofReal_mul (betaPDFReal_nonneg ha hb γ), ← ENNReal.ofReal_mul (mul_nonneg hCL hr),
    collapsedJoint, consistencyPrior_eq, add_comm (numConsistent E : ℝ) a,
    add_comm (numInconsistent E : ℝ) b]
  have h := betaPDFReal_mul_pow ha hb (numConsistent E) (numInconsistent E) γ
  rw [show betaPDFReal a b γ * (p.collapsedLik lam Z E *
      (γ ^ numConsistent E * (1 - γ) ^ numInconsistent E)) =
      p.collapsedLik lam Z E * (betaPDFReal a b γ *
        (γ ^ numConsistent E * (1 - γ) ^ numInconsistent E)) by ring, h]
  ring_nf

end ReadData

namespace ReadData

variable {D : Type*} [Fintype D] {n : ℕ} (p : ReadData D n)

/-- **The collapsed joint probability is nonnegative.** If `λ_j > 0` for every `j`,
`h_{i,j}^{(d)} ≥ 0` for all `d`, `i`, `j`, and `0 ≤ γ ≤ 1`, then
`ReadData.collapsedJoint λ Z E γ ≥ 0`.

Source: W. V. Li, A. Zhao, S. Zhang and J. J. Li, *MSIQ: Joint Modeling of Multiple RNA-seq Samples
for Accurate Isoform Quantification*, arXiv:1603.05915v3 (2017),
<https://doi.org/10.48550/arXiv.1603.05915>, Section 2.5, the display that integrates out `τ`. -/
theorem collapsedJoint_nonneg {lam : Fin (n + 1) → ℝ} (hlam : ∀ j, 0 < lam j)
    (hlik : ∀ d i j, 0 ≤ p.lik d i j) (Z : p.Origins) (E : D → Bool) {γ : ℝ} (hγ0 : 0 ≤ γ)
    (hγ1 : γ ≤ 1) : 0 ≤ p.collapsedJoint lam Z E γ := by
  refine mul_nonneg (p.collapsedLik_nonneg hlam hlik Z E) ?_
  rw [consistencyPrior_eq]
  exact mul_nonneg (pow_nonneg hγ0 _) (pow_nonneg (sub_nonneg.mpr hγ1) _)

/-- **Adding a sample to the consistent group adds its counts.** For origins `Z`, indicators `E`,
a sample `d` and an isoform `j`, the pooled count of `j` with `E d` set to `true` is the pooled
count with `E d` set to `false` plus the count `n_j^{(d)}` of sample `d`.

Source: W. V. Li, A. Zhao, S. Zhang and J. J. Li, *MSIQ: Joint Modeling of Multiple RNA-seq Samples
for Accurate Isoform Quantification*, arXiv:1603.05915v3 (2017),
<https://doi.org/10.48550/arXiv.1603.05915>, Section 2.5, `B_1` with `E_d = 1` and with `E_d = 0` in
(2.3). -/
theorem pooledCounts_update_true [DecidableEq D] (Z : p.Origins) (E : D → Bool) (d : D)
    (j : Fin (n + 1)) :
    p.pooledCounts Z (Function.update E d true) j =
      p.pooledCounts Z (Function.update E d false) j + counts (Z d) j := by
  unfold pooledCounts
  rw [← Finset.add_sum_erase _ _ (mem_univ d), ← Finset.add_sum_erase _ _ (mem_univ d),
    Function.update_self, Function.update_self]
  have h : ∑ x ∈ univ.erase d, (if Function.update E d true x then counts (Z x) j else 0) =
      ∑ x ∈ univ.erase d, (if Function.update E d false x then counts (Z x) j else 0) :=
    Finset.sum_congr rfl fun x hx ↦ by
      rw [Function.update_of_ne (ne_of_mem_erase hx), Function.update_of_ne (ne_of_mem_erase hx)]
  simp only [↓reduceIte, Bool.false_eq_true, h]
  ring

/-- **Odds of a consistency indicator.** If `λ_j > 0` for every `j`, the generating probability
of the reads under the origins `Z` is nonzero and `0 < γ < 1`, then for indicators `E` and a
sample `d`, the collapsed joint probability with `E d` set to `true` divided by the one with
`E d` set to `false` is `ReadData.consistentOdds λ Z E d γ`.

Source: W. V. Li, A. Zhao, S. Zhang and J. J. Li, *MSIQ: Joint Modeling of Multiple RNA-seq Samples
for Accurate Isoform Quantification*, arXiv:1603.05915v3 (2017),
<https://doi.org/10.48550/arXiv.1603.05915>, Section 2.5, (2.3). -/
theorem collapsedJoint_update_div [DecidableEq D] {lam : Fin (n + 1) → ℝ}
    (hlam : ∀ j, 0 < lam j) (Z : p.Origins) (hZ : p.readLik Z ≠ 0) (E : D → Bool) (d : D)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    p.collapsedJoint lam Z (Function.update E d true) γ /
        p.collapsedJoint lam Z (Function.update E d false) γ =
      p.consistentOdds lam Z E d γ := by
  have hrest : ∀ b : Bool, ∀ (f : Bool → D → ℝ),
      ∏ x ∈ univ.erase d, f (Function.update E d b x) x = ∏ x ∈ univ.erase d, f (E x) x :=
    fun b f ↦ Finset.prod_congr rfl fun x hx ↦ by rw [Function.update_of_ne (ne_of_mem_erase hx)]
  set R₁ := ∏ x ∈ univ.erase d, (if E x then 1 else marginalLik lam (counts (Z x))) with hR₁
  set R₂ := ∏ x ∈ univ.erase d, (if E x then γ else 1 - γ) with hR₂
  have hR₁0 : R₁ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun x _ ↦ by
    split_ifs
    exacts [one_ne_zero, (marginalLik_pos hlam _).ne']
  have hR₂0 : R₂ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun x _ ↦ by
    split_ifs
    exacts [hγ0.ne', (sub_pos.mpr hγ1).ne']
  have hsplit : ∀ b : Bool, p.collapsedJoint lam Z (Function.update E d b) γ =
      p.readLik Z * marginalLik lam (p.pooledCounts Z (Function.update E d b)) *
        ((if b then 1 else marginalLik lam (counts (Z d))) * R₁) *
          ((if b then γ else 1 - γ) * R₂) := fun b ↦ by
    rw [collapsedJoint, collapsedLik, consistencyPrior, ← Finset.mul_prod_erase _ _ (mem_univ d),
      ← Finset.mul_prod_erase _ _ (mem_univ d), Function.update_self,
      hrest b fun e x ↦ if e then 1 else marginalLik lam (counts (Z x)),
      hrest b fun e x ↦ if e then γ else 1 - γ]
  have h1 := marginalLik_pos hlam (p.pooledCounts Z (Function.update E d false))
  have h2 := marginalLik_pos hlam (counts (Z d))
  have h3 : (1 - γ) ≠ 0 := (sub_pos.mpr hγ1).ne'
  rw [hsplit, hsplit, consistentOdds]
  simp only [↓reduceIte, Bool.false_eq_true]
  field_simp

/-- **Full conditional of a consistency indicator.** If `λ_j > 0` for every `j`,
`h_{i,j}^{(d)} ≥ 0` for all `d`, `i`, `j`, the generating probability of the reads under the
origins `Z` is nonzero and `0 < γ < 1`, then for indicators `E` and a sample `d`, the
probability that `E_d = 1` given everything else is `o / (1 + o)` with
`o = ReadData.consistentOdds λ Z E d γ`: `E_d` is Bernoulli with odds `o`.

Source: W. V. Li, A. Zhao, S. Zhang and J. J. Li, *MSIQ: Joint Modeling of Multiple RNA-seq Samples
for Accurate Isoform Quantification*, arXiv:1603.05915v3 (2017),
<https://doi.org/10.48550/arXiv.1603.05915>, Section 2.5, (2.3). -/
theorem consistentConditional_eq [DecidableEq D] {lam : Fin (n + 1) → ℝ}
    (hlam : ∀ j, 0 < lam j) (hlik : ∀ d i j, 0 ≤ p.lik d i j) (Z : p.Origins)
    (hZ : p.readLik Z ≠ 0) (E : D → Bool) (d : D) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    p.consistentConditional lam Z E d γ =
      p.consistentOdds lam Z E d γ / (1 + p.consistentOdds lam Z E d γ) := by
  have hrl : 0 < p.readLik Z := lt_of_le_of_ne
    (Finset.prod_nonneg fun d _ ↦ Finset.prod_nonneg fun i _ ↦ hlik d i _) (Ne.symm hZ)
  have hJ0 : 0 < p.collapsedJoint lam Z (Function.update E d false) γ := by
    refine mul_pos (mul_pos (mul_pos hrl (marginalLik_pos hlam _))
      (Finset.prod_pos fun x _ ↦ ?_)) (Finset.prod_pos fun x _ ↦ ?_)
    · split_ifs
      exacts [one_pos, marginalLik_pos hlam _]
    · split_ifs
      exacts [hγ0, sub_pos.mpr hγ1]
  have h := p.collapsedJoint_update_div hlam Z hZ E d hγ0 hγ1
  rw [div_eq_iff hJ0.ne'] at h
  rw [consistentConditional, h]
  have hodds : 0 ≤ p.consistentOdds lam Z E d γ := by
    unfold consistentOdds
    exact mul_nonneg (div_nonneg hγ0.le (sub_pos.mpr hγ1).le) (div_nonneg
      (marginalLik_pos hlam _).le (mul_pos (marginalLik_pos hlam _) (marginalLik_pos hlam _)).le)
  field_simp
  ring

/-- **The full conditional of a read origin sums to one.** For origins `Z`, indicators `E`, `γ`
and read `i` of sample `d`, if the collapsed joint probabilities of the reassignments of the read
do not sum to `0`, then `∑_j q_{i,j}^{(d)} = 1`.

Source: W. V. Li, A. Zhao, S. Zhang and J. J. Li, *MSIQ: Joint Modeling of Multiple RNA-seq Samples
for Accurate Isoform Quantification*, arXiv:1603.05915v3 (2017),
<https://doi.org/10.48550/arXiv.1603.05915>, Section 2.5, (2.4). -/
theorem sum_originConditional [DecidableEq D] (lam : Fin (n + 1) → ℝ) (Z : p.Origins)
    (E : D → Bool) (γ : ℝ) (d : D) (i : Fin (p.reads d))
    (h : ∑ j', p.collapsedJoint lam (p.updateOrigin Z d i j') E γ ≠ 0) :
    ∑ j, p.originConditional lam Z E γ d i j = 1 := by
  unfold originConditional
  rw [← Finset.sum_div, div_self h]

/-- **The full conditional of a read origin is nonnegative.** If `λ_j > 0` for every `j`,
`h_{i,j}^{(d)} ≥ 0` for all `d`, `i`, `j`, and `0 ≤ γ ≤ 1`, then `q_{i,j}^{(d)} ≥ 0` for every
read `i` of every sample `d` and every isoform `j`.

Source: W. V. Li, A. Zhao, S. Zhang and J. J. Li, *MSIQ: Joint Modeling of Multiple RNA-seq Samples
for Accurate Isoform Quantification*, arXiv:1603.05915v3 (2017),
<https://doi.org/10.48550/arXiv.1603.05915>, Section 2.5, (2.4). -/
theorem originConditional_nonneg [DecidableEq D] {lam : Fin (n + 1) → ℝ} (hlam : ∀ j, 0 < lam j)
    (hlik : ∀ d i j, 0 ≤ p.lik d i j) (Z : p.Origins) (E : D → Bool) {γ : ℝ} (hγ0 : 0 ≤ γ)
    (hγ1 : γ ≤ 1) (d : D) (i : Fin (p.reads d)) (j : Fin (n + 1)) :
    0 ≤ p.originConditional lam Z E γ d i j :=
  div_nonneg (p.collapsedJoint_nonneg hlam hlik _ E hγ0 hγ1)
    (Finset.sum_nonneg fun _ _ ↦ p.collapsedJoint_nonneg hlam hlik _ E hγ0 hγ1)

/-- **One draw's proportions are positive.** If `λ_j > 0` for every `j`, then every entry of
`ReadData.consistentDraw λ Z E` is positive.

Source: W. V. Li, A. Zhao, S. Zhang and J. J. Li, *MSIQ: Joint Modeling of Multiple RNA-seq Samples
for Accurate Isoform Quantification*, arXiv:1603.05915v3 (2017),
<https://doi.org/10.48550/arXiv.1603.05915>, Section 2.6, (2.6). -/
theorem consistentDraw_pos {lam : Fin (n + 1) → ℝ} (hlam : ∀ j, 0 < lam j) (Z : p.Origins)
    (E : D → Bool) (j : Fin (n + 1)) : 0 < p.consistentDraw lam Z E j := by
  have hs : 0 < ∑ j', lam j' := Finset.sum_pos (fun j _ ↦ hlam j) univ_nonempty
  have hr : 0 ≤ ∑ d, if E d then (p.reads d : ℝ) else 0 :=
    Finset.sum_nonneg fun d _ ↦ by split_ifs <;> positivity
  unfold consistentDraw
  have := hlam j
  positivity

/-- **One draw's proportions sum to one.** If `λ_j > 0` for every `j`, then the entries of
`ReadData.consistentDraw λ Z E` sum to `1`.

Source: W. V. Li, A. Zhao, S. Zhang and J. J. Li, *MSIQ: Joint Modeling of Multiple RNA-seq Samples
for Accurate Isoform Quantification*, arXiv:1603.05915v3 (2017),
<https://doi.org/10.48550/arXiv.1603.05915>, Section 2.6, (2.6). -/
theorem sum_consistentDraw {lam : Fin (n + 1) → ℝ} (hlam : ∀ j, 0 < lam j) (Z : p.Origins)
    (E : D → Bool) : ∑ j, p.consistentDraw lam Z E j = 1 := by
  have hs : 0 < ∑ j', lam j' := Finset.sum_pos (fun j _ ↦ hlam j) univ_nonempty
  have hr : 0 ≤ ∑ d, if E d then (p.reads d : ℝ) else 0 :=
    Finset.sum_nonneg fun d _ ↦ by split_ifs <;> positivity
  have hpool : ∑ j, (p.pooledCounts Z E j : ℝ) = ∑ d, if E d then (p.reads d : ℝ) else 0 := by
    have := congrArg (Nat.cast (R := ℝ)) (p.sum_pooledCounts Z E)
    push_cast at this
    exact this
  unfold consistentDraw
  rw [← Finset.sum_div, Finset.sum_add_distrib, hpool, div_self (by positivity)]

/-- **One draw's proportions are a Dirichlet mean.** If `λ_j > 0` for every `j`, then
`α^{(Z, E)}_j` is the mean of the `j`-th entry under `Dir(λ + n^E)`, where `n^E` are the pooled
counts of the consistent samples.

Source: W. V. Li, A. Zhao, S. Zhang and J. J. Li, *MSIQ: Joint Modeling of Multiple RNA-seq Samples
for Accurate Isoform Quantification*, arXiv:1603.05915v3 (2017),
<https://doi.org/10.48550/arXiv.1603.05915>, the supplementary information of the arXiv source,
"Proof of Lemma 2.1" (`α | Z, E, R, λ, a, b ∼ Dirichlet(λ')` and its mean). -/
theorem ofReal_consistentDraw {lam : Fin (n + 1) → ℝ} (hlam : ∀ j, 0 < lam j) (Z : p.Origins)
    (E : D → Bool) (j : Fin (n + 1)) :
    ENNReal.ofReal (p.consistentDraw lam Z E j) =
      ∫⁻ θ, ENNReal.ofReal (θ j) ∂dirichletMeasure fun j' ↦ lam j' + p.pooledCounts Z E j' := by
  rw [lintegral_dirichletMeasure_apply fun j' ↦ by have := hlam j'; positivity, consistentDraw,
    Finset.sum_add_distrib]
  congr 3
  exact_mod_cast (p.sum_pooledCounts Z E).symm

/-- **The MSIQ estimator sums to one.** If `λ_j > 0` for every `j` and `T ≥ 1`, then the entries
of the MSIQ estimator after `T` draws sum to `1`.

Source: W. V. Li, A. Zhao, S. Zhang and J. J. Li, *MSIQ: Joint Modeling of Multiple RNA-seq Samples
for Accurate Isoform Quantification*, arXiv:1603.05915v3 (2017),
<https://doi.org/10.48550/arXiv.1603.05915>, Section 2.6, the estimator `α̂^MSIQ`. -/
theorem sum_msiqEstimator {lam : Fin (n + 1) → ℝ} (hlam : ∀ j, 0 < lam j)
    (X : ℕ → p.Origins × (D → Bool)) {T : ℕ} (hT : 1 ≤ T) :
    ∑ j, p.msiqEstimator lam X T j = 1 := by
  unfold msiqEstimator
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp_rw [p.sum_consistentDraw hlam]
  rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one, add_tsub_cancel_right]
  have : (T : ℝ) ≠ 0 := by exact_mod_cast (by omega : T ≠ 0)
  field_simp

/-- **The MSIQ estimator is positive.** If `λ_j > 0` for every `j` and `T ≥ 1`, then every entry of
the MSIQ estimator after `T` draws is positive.

Source: W. V. Li, A. Zhao, S. Zhang and J. J. Li, *MSIQ: Joint Modeling of Multiple RNA-seq Samples
for Accurate Isoform Quantification*, arXiv:1603.05915v3 (2017),
<https://doi.org/10.48550/arXiv.1603.05915>, Section 2.6, the estimator `α̂^MSIQ`. -/
theorem msiqEstimator_pos {lam : Fin (n + 1) → ℝ} (hlam : ∀ j, 0 < lam j)
    (X : ℕ → p.Origins × (D → Bool)) {T : ℕ} (hT : 1 ≤ T) (j : Fin (n + 1)) :
    0 < p.msiqEstimator lam X T j := by
  unfold msiqEstimator
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  refine mul_pos (by positivity) (Finset.sum_pos (fun t _ ↦ p.consistentDraw_pos hlam _ _ j) ?_)
  exact ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hT⟩⟩

end ReadData

namespace ReadData

variable {D : Type*} [Fintype D] [DecidableEq D] {n : ℕ} (p : ReadData D n)

omit [DecidableEq D] in
/-- **The evidence is finite.** If `λ_j > 0` for every `j`, `h_{i,j}^{(d)} ≥ 0` for all `d`, `i`,
`j`, `a > 0` and `b > 0`, then `P(R, Z, E | λ, a, b) < ∞`.

Source: W. V. Li, A. Zhao, S. Zhang and J. J. Li, *MSIQ: Joint Modeling of Multiple RNA-seq Samples
for Accurate Isoform Quantification*, arXiv:1603.05915v3 (2017),
<https://doi.org/10.48550/arXiv.1603.05915>, Section 2.5, the display that integrates out `τ`. -/
theorem evidence_ne_top {lam : Fin (n + 1) → ℝ} (hlam : ∀ j, 0 < lam j)
    (hlik : ∀ d i j, 0 ≤ p.lik d i j) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (Z : p.Origins)
    (E : D → Bool) : p.evidence lam a b Z E ≠ ⊤ := by
  rw [p.evidence_eq hlam hlik ha hb]
  exact ENNReal.ofReal_ne_top

/-- **The posterior of the latent variables is at most one.** For all `λ`, `a`, `b`, origins `Z`
and indicators `E`, `P(Z, E | R, λ, a, b) ≤ 1`.

Source: W. V. Li, A. Zhao, S. Zhang and J. J. Li, *MSIQ: Joint Modeling of Multiple RNA-seq Samples
for Accurate Isoform Quantification*, arXiv:1603.05915v3 (2017),
<https://doi.org/10.48550/arXiv.1603.05915>, the supplementary information of the arXiv source,
"Proof of Lemma 2.1". -/
theorem latentPosterior_le_one (lam : Fin (n + 1) → ℝ) (a b : ℝ) (Z : p.Origins)
    (E : D → Bool) : p.latentPosterior lam a b Z E ≤ 1 :=
  (ENNReal.div_le_div_right (Finset.single_le_sum (f := fun s : p.Origins × (D → Bool) ↦
    p.evidence lam a b s.1 s.2) (fun _ _ ↦ zero_le) (mem_univ (Z, E))) _).trans
    ENNReal.div_self_le_one

/-- **The posterior of the latent variables sums to one.** If `λ_j > 0` for every `j`,
`h_{i,j}^{(d)} ≥ 0` for all `d`, `i`, `j`, `a > 0`, `b > 0` and the evidences of all origins and
indicators do not sum to `0`, then `∑_{Z, E} P(Z, E | R, λ, a, b) = 1`.

Source: W. V. Li, A. Zhao, S. Zhang and J. J. Li, *MSIQ: Joint Modeling of Multiple RNA-seq Samples
for Accurate Isoform Quantification*, arXiv:1603.05915v3 (2017),
<https://doi.org/10.48550/arXiv.1603.05915>, the supplementary information of the arXiv source,
"Proof of Lemma 2.1". -/
theorem sum_latentPosterior {lam : Fin (n + 1) → ℝ} (hlam : ∀ j, 0 < lam j)
    (hlik : ∀ d i j, 0 ≤ p.lik d i j) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : ∑ s : p.Origins × (D → Bool), p.evidence lam a b s.1 s.2 ≠ 0) :
    ∑ s : p.Origins × (D → Bool), p.latentPosterior lam a b s.1 s.2 = 1 := by
  unfold latentPosterior
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul, ENNReal.mul_inv_cancel h
    (ENNReal.sum_ne_top.mpr fun s _ ↦ p.evidence_ne_top hlam hlik ha hb s.1 s.2)]

/-- **Posterior mean by the tower property.** If `λ_j > 0` for every `j`, `h_{i,j}^{(d)} ≥ 0` for
all `d`, `i`, `j`, `a > 0` and `b > 0`, then for every isoform `j`,
$$\mathbb E(\alpha_j \mid R, \lambda, a, b) = \sum_{Z, E} P(Z, E \mid R, \lambda, a, b)\,
\alpha^{(Z, E)}_j,$$
with `α^{(Z, E)} = ReadData.consistentDraw λ Z E`.

Source: W. V. Li, A. Zhao, S. Zhang and J. J. Li, *MSIQ: Joint Modeling of Multiple RNA-seq Samples
for Accurate Isoform Quantification*, arXiv:1603.05915v3 (2017),
<https://doi.org/10.48550/arXiv.1603.05915>, the supplementary information of the arXiv source,
"Proof of Lemma 2.1" (`E_π[g_j(X)] = E(α_j | R, λ, a, b)`). -/
theorem posteriorMean_eq_sum {lam : Fin (n + 1) → ℝ} (hlam : ∀ j, 0 < lam j)
    (hlik : ∀ d i j, 0 ≤ p.lik d i j) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (j : Fin (n + 1)) :
    p.posteriorMean lam a b j = ∑ s : p.Origins × (D → Bool),
      p.latentPosterior lam a b s.1 s.2 * ENNReal.ofReal (p.consistentDraw lam s.1 s.2 j) := by
  unfold posteriorMean latentPosterior
  simp_rw [p.lintegral_ofReal_mul_jointWeight hlam hlik ha hb, div_eq_mul_inv, Finset.sum_mul]
  exact Finset.sum_congr rfl fun s _ ↦ by ring

/-- **The MSIQ estimator through visit frequencies.** For draws `X` and every `T`, the MSIQ
estimator after `T` draws is `∑_{s} f_T(s) α^{(s)}_j`, where `f_T(s)` is the number of
`t ∈ {1, …, T}` with `X t = s`, divided by `T`.

Source: W. V. Li, A. Zhao, S. Zhang and J. J. Li, *MSIQ: Joint Modeling of Multiple RNA-seq Samples
for Accurate Isoform Quantification*, arXiv:1603.05915v3 (2017),
<https://doi.org/10.48550/arXiv.1603.05915>, Section 2.6, the estimator `α̂^MSIQ`. -/
theorem msiqEstimator_eq_sum (lam : Fin (n + 1) → ℝ) (X : ℕ → p.Origins × (D → Bool))
    (T : ℕ) (j : Fin (n + 1)) :
    p.msiqEstimator lam X T j = ∑ s : p.Origins × (D → Bool),
      (#{t ∈ Icc 1 T | X t = s} : ℝ) / T * p.consistentDraw lam s.1 s.2 j := by
  unfold msiqEstimator
  rw [← Finset.sum_fiberwise (Icc 1 T) X, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.sum_congr rfl fun t ht ↦ by rw [(Finset.mem_filter.mp ht).2], Finset.sum_const,
    nsmul_eq_mul]
  ring

/-- **Consistency of the MSIQ estimator (Lemma 2.1).** Let `λ_j > 0` for every `j`,
`h_{i,j}^{(d)} ≥ 0` for all `d`, `i`, `j`, `a > 0` and `b > 0`, and let `X t = (Z^{(t)}, E^{(t)})`
be draws whose visit frequencies converge: for every `(Z, E)`, the number of `t ∈ {1, …, T}` with
`X t = (Z, E)`, divided by `T`, tends to `P(Z, E | R, λ, a, b)` as `T → ∞`. Then for every
isoform `j`,
$$\lim_{T\to\infty} \hat\alpha^{\mathrm{MSIQ}}_j = \mathbb E(\alpha_j \mid R, \lambda, a, b).$$
The source derives the convergence of the visit frequencies from the ergodic theorem for the
Gibbs chain, which is not proved here.

Source: W. V. Li, A. Zhao, S. Zhang and J. J. Li, *MSIQ: Joint Modeling of Multiple RNA-seq Samples
for Accurate Isoform Quantification*, arXiv:1603.05915v3 (2017),
<https://doi.org/10.48550/arXiv.1603.05915>, Section 2.6, Lemma 2.1, and the supplementary
information of the arXiv source, "Proof of Lemma 2.1". -/
theorem tendsto_msiqEstimator {lam : Fin (n + 1) → ℝ} (hlam : ∀ j, 0 < lam j)
    (hlik : ∀ d i j, 0 ≤ p.lik d i j) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (X : ℕ → p.Origins × (D → Bool))
    (hX : ∀ s : p.Origins × (D → Bool), Tendsto (fun T : ℕ ↦ (#{t ∈ Icc 1 T | X t = s} : ℝ) / T)
      atTop (𝓝 (p.latentPosterior lam a b s.1 s.2).toReal)) (j : Fin (n + 1)) :
    Tendsto (fun T ↦ p.msiqEstimator lam X T j) atTop (𝓝 (p.posteriorMean lam a b j).toReal) := by
  have hlim : (p.posteriorMean lam a b j).toReal = ∑ s : p.Origins × (D → Bool),
      (p.latentPosterior lam a b s.1 s.2).toReal * p.consistentDraw lam s.1 s.2 j := by
    rw [p.posteriorMean_eq_sum hlam hlik ha hb, ENNReal.toReal_sum fun s _ ↦
      ENNReal.mul_ne_top ((p.latentPosterior_le_one lam a b s.1 s.2).trans_lt ENNReal.one_lt_top).ne
        ENNReal.ofReal_ne_top]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (p.consistentDraw_pos hlam _ _ j).le]
  simp_rw [p.msiqEstimator_eq_sum, hlim]
  exact tendsto_finsetSum _ fun s _ ↦ (hX s).mul_const _

end ReadData

/-- **The prior of the parameters is a probability measure.** If `λ_j > 0` for every `j`, `a > 0`
and `b > 0`, then `paramPrior λ a b` is a probability measure.

Source: W. V. Li, A. Zhao, S. Zhang and J. J. Li, *MSIQ: Joint Modeling of Multiple RNA-seq Samples
for Accurate Isoform Quantification*, arXiv:1603.05915v3 (2017),
<https://doi.org/10.48550/arXiv.1603.05915>, Section 2.3, the priors of `α`, `β^{(d)}` and `γ`. -/
theorem isProbabilityMeasure_paramPrior {D : Type*} [Fintype D] {n : ℕ} {lam : Fin (n + 1) → ℝ}
    (hlam : ∀ j, 0 < lam j) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsProbabilityMeasure (paramPrior (D := D) lam a b) := by
  have : IsProbabilityMeasure (dirichletMeasure lam) := isProbabilityMeasure_dirichletMeasure hlam
  have : IsProbabilityMeasure (betaMeasure a b) := isProbabilityMeasureBeta ha hb
  unfold paramPrior
  infer_instance

namespace ReadData

variable {D : Type*} [Fintype D] {n : ℕ} (p : ReadData D n)

/-- **The joint density almost surely.** If `λ_j > 0` for every `j`, `a > 0`, `b > 0` and
`h_{i,j}^{(d)} ≥ 0` for all `d`, `i`, `j`, then for `paramPrior λ a b`-almost every parameter
`θ = ((α, β), γ)`, `ReadData.jointWeight Z E θ` is `ENNReal.ofReal` of
`ReadData.completeLik (proportions E α β) Z * consistencyPrior E γ`.

Source: W. V. Li, A. Zhao, S. Zhang and J. J. Li, *MSIQ: Joint Modeling of Multiple RNA-seq Samples
for Accurate Isoform Quantification*, arXiv:1603.05915v3 (2017),
<https://doi.org/10.48550/arXiv.1603.05915>, Section 2.4, the factors `P(R, Z | τ, E)` and
`P(E | γ)`. -/
theorem ae_jointWeight_eq_ofReal {lam : Fin (n + 1) → ℝ} (hlam : ∀ j, 0 < lam j)
    (hlik : ∀ d i j, 0 ≤ p.lik d i j) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (Z : p.Origins)
    (E : D → Bool) :
    ∀ᵐ θ ∂paramPrior lam a b, p.jointWeight Z E θ =
      ENNReal.ofReal (p.completeLik (proportions E θ.1.1 θ.1.2) Z * consistencyPrior E θ.2) := by
  filter_upwards [ae_paramPrior hlam ha hb] with θ hθ
  refine p.jointWeight_eq_ofReal hlik Z E fun d j ↦ ?_
  unfold proportions
  split_ifs
  exacts [(hθ.1.1 j).le, (hθ.2 d |>.1 j).le]

end ReadData

end Domains.Biology.Transcriptomics.ConsistentGroupIsoformProportions
