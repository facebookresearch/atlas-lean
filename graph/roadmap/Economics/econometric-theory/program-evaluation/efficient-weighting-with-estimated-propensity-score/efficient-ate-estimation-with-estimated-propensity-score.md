# Weighting by a series logit estimate of the propensity score: asymptotic normality for the average treatment effect

In the setting of [treatment effects under unconfoundedness](treatment-effects-under-unconfoundedness-and-weighting-estimators.md), let $(Y_i, T_i, X_i)$, $i = 1, \dots, N$, be independent and identically distributed copies of $(Y, T, X)$, with $X$ of dimension $r$.

*Series logit estimate.* Fix a sequence $(\lambda(k))_{k \ge 1}$ of multi-indices in $\mathbb N^r$ that contains every multi-index exactly once and satisfies $|\lambda(k)| \le |\lambda(k + 1)|$, where $|\lambda| = \sum_j \lambda_j$. For $K \ge 1$ let $R_K(x) = (x^{\lambda(1)}, \dots, x^{\lambda(K)})'$, let $\hat\pi_K$ be a maximizer of

$$
\sum_{i=1}^N \{T_i\ln\Lambda(R_K(X_i)'\pi) + (1 - T_i)\ln(1 - \Lambda(R_K(X_i)'\pi))\}
$$

over $\pi \in \mathbb R^K$ on the event $M_N$ that a maximizer exists, and any measurable $\mathbb R^K$-valued choice off $M_N$, and put $\hat p(x) = \Lambda(R_K(x)'\hat\pi_K)$, which lies in $(0, 1)$. Let $\hat\tau$ be the weighting estimator with this $\hat p$.

- *Assumption 2.* The support of $X$ is a product $\prod_{j=1}^r [x_{lj}, x_{uj}]$ of compact intervals, and $X$ has a density bounded and bounded away from $0$ on it.
- *Assumption 3.* $E[Y(0)^2] < \infty$, $E[Y(1)^2] < \infty$, and $\mu_0$ and $\mu_1$ are continuously differentiable on the support.
- *Assumption 4.* $p^*$ is continuously differentiable of order $s \ge 7r$ on the support and satisfies overlap.
- *Assumption 5.* $K = \lceil N^\nu \rceil$ for a constant $\nu$ with $1/(4(s/r - 1)) < \nu < 1/9$.

**Theorem.** Under unconfoundedness and Assumptions 2–5, and if $P(M_N) \to 1$, as $N \to \infty$:

1. $\hat\tau \to \tau^*$ in probability;
2. $\sqrt N (\hat\tau - \tau^*)$ converges in distribution to $N(0, V)$ with

    $$
    V = E[(\tau(X) - \tau^*)^2 + \sigma_1^2(X)/p^*(X) + \sigma_0^2(X)/(1 - p^*(X))],
    $$

    the variance given by [Hahn's variance formula](../../../../Probability/causal-inference/augmented-inverse-probability-weighting/hahn-variance/variance-aipw-score.md) (since $\psi + \alpha = \psi_{\mathrm{AIPW}} - \tau^*$).

This page states parts (i) and (ii) of the source's Theorem 1, reading its $K = N^\nu$ as $\lceil N^\nu \rceil$; the source's efficiency statement, part (iii), is not stated here.

## Depends on

- [Treatment effects under unconfoundedness and weighting estimators](treatment-effects-under-unconfoundedness-and-weighting-estimators.md)
- [Hahn's variance formula](../../../../Probability/causal-inference/augmented-inverse-probability-weighting/hahn-variance/variance-aipw-score.md)

## Proof depends on

- [Multivariate central limit theorem](../../../../Probability/central-limit-theorems/multivariate-central-limit-theorem/tendsto-in-distribution-inv-sqrt-smul-su.md)

## Sources

- K. Hirano, G. W. Imbens and G. Ridder, "Efficient estimation of average treatment effects using the estimated propensity score", *Econometrica* 71(4):1161–1189, 2003, <https://doi.org/10.1111/1468-0262.00442>: Section 4.1, the series logit estimator, Assumptions 2–5 and Theorem 1; Appendices A and B.
