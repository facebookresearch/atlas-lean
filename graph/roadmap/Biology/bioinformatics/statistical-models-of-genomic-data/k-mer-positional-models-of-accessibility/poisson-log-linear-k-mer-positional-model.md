# Poisson log-linear $k$-mer positional model of chromatin accessibility

Let $I \subseteq \mathbb Z$ be the finite set of observed genomic bases, for example $I = \{0,\ldots,N\}$ for a nonnegative integer $N$. For each $i \in I$, let $c_i \in \mathbb N$ be the number of sequencing reads (for instance DNase-seq cuts) assigned to base $i$. The genome assigns one of four letters to every integer position, including those outside $I$. Write $g_i^k$ for the word of length $k$ starting at $i$.

Fix nonnegative integers $K$ and $M$. For each $1 \le k \le K$, let $\theta^k$ be a real $4^k \times 2M$ matrix. Its entry $\theta^k_{(s,d)}$ is the effect of word $s$ on the log read rate at displacement $d \in \{1-M,\ldots,M\}$ from its start. With a global offset $\theta_0 \in \mathbb R$, the Poisson mean at $i$ is

$$\lambda_i = \exp\left[ \left( \sum_{k=1}^{K} \sum_{j=-M}^{M-1} \theta^k_{\left(g^k_{i+j},\, -j\right)} \right) - \theta_0 \right].$$

For $\eta \in \mathbb R$ and $\theta=(\theta^1,\ldots,\theta^K)$, define the $\ell_1$-penalized Poisson objective

$$L_\eta(\theta,\theta_0) = \sum_{i\in I} \bigl(c_i \log \lambda_i - \lambda_i\bigr) - \eta \sum_{k=1}^K \lVert \theta^k \rVert_1 .$$

Here $\lVert \theta^k \rVert_1$ sums the absolute values of all entries. Empty sums are zero: if $K=0$ or $M=0$ only the offset affects the rate, and if $I$ is empty only the penalty term remains. For independent Poisson counts, the first sum is the [log-likelihood](../../../../Probability/statistical-estimation/likelihood-fisher-information-and-efficiency/likelihood-and-maximum-likelihood-estimators/poisson-log-lik.md) with the count-only terms $-\log(c_i!)$ omitted. Fitting uses $\eta \ge 0$ and seeks to maximize $L_\eta$ over the matrices and the unpenalized offset.

Each $k$-mer thus carries a learned spatial profile of effects on accessibility over a window of $2M$ bases, and effects combine *log-additively*, that is, multiplicatively on the read-rate scale, which is the sense in which sequence features act synergistically rather than additively.

## Fitting properties

The [log rate](log-rate-2.md) is linear in the parameters. For $\eta \ge 0$, the [objective is concave](concave-on-penalized-log-likelihood.md) and [every local maximum is global](is-max-on-of-is-local-max.md). A [maximum exists](exists-is-max-on-penalized-log-likelihoo.md) when $\eta > 0$ and some observed count is positive.

The [partial derivative in $\theta^k_{(s,d)}$](has-deriv-at-log-likelihood-effect.md) of the unpenalized log-likelihood sums the residuals $c_{i+d} - \lambda_{i+d}$ over starts $i$ of word $s$ with $i+d \in I$. The [partial derivative in $\theta_0$](has-deriv-at-log-likelihood-offset.md) is minus the total residual. See also the [general Poisson derivative formula](../../../detecting-selection/distribution-of-fitness-effects/has-fderiv-at-poisson-log-lik.md).

## Remarks

The model treats the whole genome as one continuous regulatory sequence, with no curated set of candidate regions and no discriminative training against a background set, so the parameters are estimated from every base. Log-additivity is the substantive hypothesis, and it is testable: a model in which the same number of parameters combine additively on the read scale, trained identically, predicts held-out chromosomes less well (chromosome-wide Pearson correlation $0.74$) than the log-additive model ($0.82$), which argues that accessibility is governed multiplicatively by cooperating code words. The $\ell_1$ penalty gives sparsity over the $\sum_k 4^k \cdot 2M$ positional effects, and the Poisson link keeps the mean nonnegative and matches the count nature of the data. Evaluation on held-out chromosomes, rather than held-out positions on a trained chromosome, is what makes the fit a genuine prediction, since neighbouring positions share $k$-mers.

## Sources

- T. Hashimoto, R. I. Sherwood, D. D. Kang, et al., "A synergistic DNA logic predicts genome-wide chromatin accessibility", *Genome Research* 26 (2016), 1430–1440, <https://doi.org/10.1101/gr.199778.115> (PMC5052050). Methods, "Model setup" and "Naive inference algorithm"; Results, comparison with the nonsynergistic additive model.
