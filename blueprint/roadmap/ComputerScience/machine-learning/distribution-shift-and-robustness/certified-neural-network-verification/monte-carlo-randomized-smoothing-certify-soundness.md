# Finite-sample Monte Carlo certification guarantee for randomized smoothing

Combining $n$ independent Gaussian draws at $x$ with a one-sided Clopper–Pearson lower confidence bound $\underline{p_A}$ at level $\alpha \in (0, 1)$ certifies the smoothed prediction within radius $\sigma \Phi^{-1}(\underline{p_A})$ with probability at least $1 - \alpha$.

Let $f : \mathbb{R}^d \to Y$ be a measurable base classifier into a finite label set $Y$, let $\sigma > 0$, let $x \in \mathbb{R}^d$, and let $\alpha \in (0, 1)$ and $n \ge 1$. Consider the two-stage **CERTIFY** procedure of Cohen, Rosenfeld, and Kolter (2019):

1. Select a candidate top class $\hat{c}_A \in Y$ from an independent sample of size $n_0 \ge 1$ drawn from $\mathcal{N}(x, \sigma^2 I_d)$.
2. Draw $n$ fresh independent samples $Z_1, \dots, Z_n \sim \mathcal{N}(0, I_d)$, count $N_A = \sum_{i=1}^n \mathbf{1}_{f(x + \sigma Z_i) = \hat{c}_A} \sim \operatorname{Binomial}(n, p_{\hat{c}_A}(x))$, and compute the one-sided level-$(1 - \alpha)$ Clopper–Pearson lower confidence bound $\underline{p_A} = \mathrm{LowerConfBound}(N_A, n, 1 - \alpha)$.
3. If $\underline{p_A} > 1/2$, return $(\hat{c}_A,\, R = \sigma \Phi^{-1}(\underline{p_A}))$; otherwise return `ABSTAIN`.

Then the probability (over the Monte Carlo draws) that CERTIFY returns a non-abstaining pair $(\hat{c}_A, R)$ for which there exists $\delta \in \mathbb{R}^d$ with $\|\delta\|_2 < R$ whose true smoothed prediction differs from $\hat{c}_A$ is at most $\alpha$.

**Proof.** Conditioned on $\hat{c}_A$, the Clopper–Pearson guarantee gives $\Pr(\underline{p_A} > p_{\hat{c}_A}(x) \mid \hat{c}_A) \le \alpha$. On the complementary event $\underline{p_A} \le p_{\hat{c}_A}(x)$, whenever CERTIFY does not abstain we have $1/2 < \underline{p_A} \le p_{\hat{c}_A}(x)$, so the deterministic randomized-smoothing theorem guarantees that $\hat{c}_A$ is the unique smoothed prediction throughout $\{\|\delta\|_2 < \sigma \Phi^{-1}(\underline{p_A})\}$.

## Depends on

- [Certified radius for randomized smoothing](../randomized-smoothing-the-certified-radius/smoothed-prob-lt-of-norm-lt-quantile.md)
- [One-sided coverage of the Clopper–Pearson lower limit](../../../../Probability/hypothesis-testing/exact-binomial-tests-and-the-clopper-pearson-int/clopper-pearson-lower-coverage.md)

## Proof depends on

- [Certified radius for randomized smoothing](../randomized-smoothing-the-certified-radius/smoothed-prob-lt-of-norm-lt-quantile.md)
- [One-sided coverage of the Clopper–Pearson lower limit](../../../../Probability/hypothesis-testing/exact-binomial-tests-and-the-clopper-pearson-int/clopper-pearson-lower-coverage.md)

## Sources

- J. M. Cohen, E. Rosenfeld, and J. Z. Kolter, *Certified adversarial robustness via randomized smoothing*, Proceedings of the 36th International Conference on Machine Learning (ICML 2019), PMLR 97, 1310–1320, Proposition 2 and Section 3.2. <https://proceedings.mlr.press/v97/cohen19c.html>
