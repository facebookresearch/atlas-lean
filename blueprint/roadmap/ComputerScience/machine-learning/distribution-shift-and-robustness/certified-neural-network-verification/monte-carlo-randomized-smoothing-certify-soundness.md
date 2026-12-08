# Finite-sample Monte Carlo certification guarantee for randomized smoothing

Combining `$n$` independent Gaussian draws at `$x$` with a one-sided Clopper–Pearson lower confidence bound `$\underline{p_A}$` at level `$\alpha \in (0, 1)$` certifies the smoothed prediction within radius `$\sigma \Phi^{-1}(\underline{p_A})$` with probability at least `$1 - \alpha$`.

Let `$d \in \mathbb{N}$`, let `$f : \mathbb{R}^d \to Y$` be a measurable base classifier into a finite nonempty label set `$Y$` with its discrete measurable structure, let `$\sigma > 0$`, let `$x \in \mathbb{R}^d$`, and let `$\alpha \in (0, 1)$` and `$n \ge 1$`. Here `$\mathbb{R}^d$` has its Euclidean norm, and the smoothed prediction means the unique label maximizing the true class probability; ties count as failures of uniqueness. Consider the two-stage **CERTIFY** procedure of Cohen, Rosenfeld, and Kolter (2019):

1. Select a candidate top class `$\hat{c}_A \in Y$` from an independent sample of size `$n_0 \ge 1$` drawn from `$\mathcal{N}(x, \sigma^2 I_d)$`. Choose an empirically most frequent class, breaking ties using any fixed selector.
2. Draw `$n$` fresh independent samples `$Z_1, \dots, Z_n \sim \mathcal{N}(0, I_d)$`, count `$N_A = \sum_{i=1}^n \mathbf{1}_{f(x + \sigma Z_i) = \hat{c}_A}$`, and compute the one-sided level-`$(1 - \alpha)$` Clopper–Pearson lower confidence bound `$\underline{p_A} = \mathrm{LowerConfBound}(N_A, n, 1 - \alpha)$`. For every fixed first-stage sample, `$N_A \sim \operatorname{Binomial}(n, p_{\hat{c}_A}(x))$`, where `$p_c(x) = \Pr_{Z \sim \mathcal{N}(0,I_d)}[f(x+\sigma Z)=c]$`. In the endpoint convention that allocates half its parameter to the lower-tail error budget, `$\underline{p_A} = \mathrm{clopperPearsonLower}(n,N_A,2\alpha)$`. Both sample batches are represented by standard Gaussian noises transformed to `$x+\sigma Z$`; their joint law is the product of the two Gaussian product laws.
3. If `$\underline{p_A} > 1/2$`, return `$(\hat{c}_A,\, R = \sigma \Phi^{-1}(\underline{p_A}))$`; otherwise return `ABSTAIN`.

Then the unconditional probability (over both stages of Monte Carlo draws) that CERTIFY returns a non-abstaining pair `$(\hat{c}_A, R)$` for which there exists `$\delta \in \mathbb{R}^d$` with `$\|\delta\|_2 < R$` at which `$\hat{c}_A$` is not the unique smoothed prediction is at most `$\alpha$`. Failure of uniqueness means that some `$c \ne \hat{c}_A$` satisfies `$p_{\hat{c}_A}(x+\delta) \le p_c(x+\delta)$`.

## Expansion

Statement prerequisites:

- [Certified radius for randomized smoothing](../randomized-smoothing-the-certified-radius/smoothed-prob-lt-of-norm-lt-quantile.md)
- [One-sided coverage of the Clopper–Pearson lower limit](../../../../Probability/hypothesis-testing/exact-binomial-tests-and-the-clopper-pearson-int/clopper-pearson-lower-coverage.md)

Proof prerequisites:

- [Certified radius for randomized smoothing](../randomized-smoothing-the-certified-radius/smoothed-prob-lt-of-norm-lt-quantile.md)
- [One-sided coverage of the Clopper–Pearson lower limit](../../../../Probability/hypothesis-testing/exact-binomial-tests-and-the-clopper-pearson-int/clopper-pearson-lower-coverage.md)

## Sources

- J. M. Cohen, E. Rosenfeld, and J. Z. Kolter, *Certified adversarial robustness via randomized smoothing*, Proceedings of the 36th International Conference on Machine Learning (ICML 2019), PMLR 97, 1310–1320, Proposition 2 and Section 3.2. <https://proceedings.mlr.press/v97/cohen19c.html>
