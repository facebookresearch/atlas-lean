# Bias order, consistency and asymptotic normality of matching estimators

In the setting of the [nearest-neighbor matching estimator](matching-estimator.md), with $k$ continuous covariates, write $\sigma^2(x, w)$ for the conditional variance of $Y$ given $X = x$, $W = w$, $V_E = N\,\mathrm{Var}(\hat\tau_M \mid X, W)$ and $V_{\tau(X)} = E[(\tau(X) - \tau)^2]$. *Assumption 4*: for $w = 0, 1$, $\mu_w$ and $\sigma^2(\cdot, w)$ are Lipschitz on $\mathbb X$, the conditional fourth moments of $Y$ given $W = w$, $X = x$ are bounded uniformly in $x$, and $\sigma^2(\cdot, w)$ is bounded away from zero.

**Theorem.** Under the estimator page's Assumptions 1–3, with the number of matches $M$ fixed as $N \to \infty$:

1. if $\mu_0$ and $\mu_1$ are Lipschitz on $\mathbb X$, the conditional bias satisfies $B_M = O_p(N^{-1/k})$;
2. if Assumption 4(i) holds, $\hat\tau_M \to \tau$ in probability;
3. under Assumption 4, $(V_E + V_{\tau(X)})^{-1/2}\sqrt N(\hat\tau_M - B_M - \tau)$ converges in distribution to $N(0, 1)$, and for $k = 1$ the same holds without subtracting $B_M$.

## Depends on

- [Nearest-neighbor matching estimator of the average treatment effect](matching-estimator.md)
- [Mean and variance of the matching estimator given covariates and treatments](conditional-mean-and-variance-of-the-matching-estimator.md)

## Proof depends on

- [Lindeberg–Feller central limit theorem](../../../../Probability/central-limit-theorems/lindeberg-feller-central-limit-theorem/lindeberg-feller-clt-triangular.md)
- [Multivariate central limit theorem](../../../../Probability/central-limit-theorems/multivariate-central-limit-theorem/tendsto-in-distribution-inv-sqrt-smul-su.md)

## Sources

- A. Abadie and G. W. Imbens, "Large sample properties of matching estimators for average treatment effects", *Econometrica* 74(1):235–267, 2006, <https://doi.org/10.1111/j.1468-0262.2006.00655.x>: Section 3.1, Lemmas 1–2 and Theorem 1(i); Section 3.2, Lemma 3; Section 3.3, Assumption 4, Theorems 3(i) and 4(i) and Corollary 1(i).
