# Poisson log-linear $k$-mer positional model of chromatin accessibility

Let $c_i$ be the number of sequencing reads (for instance DNase-seq cuts) assigned to genomic base $i$, $i \in [0,N]$, and let $g^k_i$ denote the $k$-mer starting at base $i$, encoded as an integer index; the sequence is given beyond $[0,N]$ wherever the windows below reach outside it. For each $k \in \{1,\dots,K\}$ let $\theta^k$ be a parameter matrix of size $4^k \times 2M$, whose entry $\theta^k_{(s,\,d)}$ is the additive effect, on the log read rate at offset $d \in [1-M, M]$, of the $k$-mer $s$ occurring at a given position; let $\theta_0$ be a global offset. The model is log-linear in these positional effects:

$$\lambda_i = \exp\left[ \left( \sum_{k=1}^{K} \sum_{j=-M}^{M-1} \theta^k_{\left(g^k_{i+j},\, -j\right)} \right) - \theta_0 \right],$$

with reads modelled as Poisson with mean $\lambda_i$. Fitting maximizes, over the matrices $\theta^k$ and the unpenalized offset $\theta_0$, for a penalty weight $\eta \ge 0$, the $\ell_1$-penalized Poisson log-likelihood

$$\max_{\theta} \;\left( \sum_i c_i \log \lambda_i - \lambda_i \right) - \eta \sum_k \lVert \theta^k \rVert_1 .$$

Here $\lVert \theta^k \rVert_1$ is the sum of the absolute values of the entries of $\theta^k$, and the first sum, over $i \in [0,N]$, is the log-likelihood of independent Poisson counts up to the terms $-\log c_i!$. Because $\log \lambda_i$ is affine in $(\theta, \theta_0)$, the objective is concave in $(\theta, \theta_0)$, so every local maximum is a global maximum, independently of the acceleration heuristics used. A maximum exists when $\eta > 0$ and some count $c_i$ is positive, but not in general: if every $c_i$ is $0$, the objective is negative everywhere and tends to $0$ as $\theta_0 \to \infty$ with every $\theta^k = 0$. The gradient of the unpenalized log-likelihood with respect to $\theta^k_{(s,d)}$ is the sum of the residuals $c_{i+d} - \lambda_{i+d}$ over the starts $i$ of the $k$-mer $s$ with $i + d \in [0, N]$, and its derivative with respect to $\theta_0$ is minus the total residual.

Each $k$-mer thus carries a learned spatial profile of effects on accessibility over a window of $2M$ bases, and effects combine *log-additively*, that is, multiplicatively on the read-rate scale, which is the sense in which sequence features act synergistically rather than additively.

## Depends on

- [Poisson log-likelihood of counts](../../../../Probability/statistical-estimation/likelihood-fisher-information-and-efficiency/likelihood-and-maximum-likelihood-estimators/poisson-log-lik.md)

## Proof depends on

- [Derivative of the Poisson log-likelihood](../../../detecting-selection/distribution-of-fitness-effects/has-fderiv-at-poisson-log-lik.md)

## Remarks

The model treats the whole genome as one continuous regulatory sequence, with no curated set of candidate regions and no discriminative training against a background set, so the parameters are estimated from every base. Log-additivity is the substantive hypothesis, and it is testable: a model in which the same number of parameters combine additively on the read scale, trained identically, predicts held-out chromosomes less well (chromosome-wide Pearson correlation $0.74$) than the log-additive model ($0.82$), which argues that accessibility is governed multiplicatively by cooperating code words. The $\ell_1$ penalty gives sparsity over the $\sum_k 4^k \cdot 2M$ positional effects, and the Poisson link keeps the mean nonnegative and matches the count nature of the data. Evaluation on held-out chromosomes, rather than held-out positions on a trained chromosome, is what makes the fit a genuine prediction, since neighbouring positions share $k$-mers.

## Sources

- T. Hashimoto, R. I. Sherwood, D. D. Kang, et al., "A synergistic DNA logic predicts genome-wide chromatin accessibility", *Genome Research* 26 (2016), 1430–1440, <https://doi.org/10.1101/gr.199778.115> (PMC5052050). Methods, "Model setup" and "Naive inference algorithm"; Results, comparison with the nonsynergistic additive model.
