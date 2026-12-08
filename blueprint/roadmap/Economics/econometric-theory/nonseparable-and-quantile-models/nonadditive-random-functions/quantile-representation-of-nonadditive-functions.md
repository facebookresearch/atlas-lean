# Quantile representation of a normalized nonadditive function

In the setting of the [nonadditive model](nonadditive-model.md) write $X = (X_0, X_1)$, and replace full independence by:

- (I.1) $\varepsilon$ is independent of $X_1$ conditional on $X_0$;
- (I.2) for every value $x$ of $X$, $m(x, \varepsilon)$ is strictly increasing in $\varepsilon$.

**Theorem.**

1. For all $e \in E$ and all $x = (x_0, x_1)$ with $f_X(x) > 0$, $F_{\varepsilon \mid X_0 = x_0}(e) = F_{Y \mid X = x}(m(x, e))$. Thus $m(x, e)$ is the same quantile of the distribution of $Y$ given $X = x$ as $e$ is of the distribution of $\varepsilon$ given $X_0 = x_0$.
2. Suppose in addition the normalization $m(x_0, \bar x_1, \varepsilon) = \varepsilon$ for all $\varepsilon \in E$, a given $\bar x_1$ and all $x_0$ with $f_X(x_0, \bar x_1) > 0$. Then for all such $x_0$ and all $e \in E$, $F_{\varepsilon \mid X_0 = x_0}(e) = F_{Y \mid X = (x_0, \bar x_1)}(e)$, and for all $x = (x_0, x_1)$ with $f_X(x) > 0$ and $f_X(x_0, \bar x_1) > 0$,

    $$
    m(x, e) = F^{-1}_{Y \mid X = (x_0, x_1)}\bigl(F_{Y \mid X = (x_0, \bar x_1)}(e)\bigr),
    $$

where $F^{-1}_{Y \mid X = x}$ is the inverse of $F_{Y \mid X = x}$ on $m(x, E)$, on which that distribution function is strictly increasing.

So the function and the distribution of the unobservable are identified from conditional distribution functions of observables, and replacing them by kernel estimates gives the paper's estimators.

## Depends on

- [Nonadditive model with a monotone unobservable](nonadditive-model.md)

## Proof depends on

- [The quantile function as a generalized inverse of the cdf](../../../../Probability/distributions/distribution-functions/quantile-function-and-inverse-transform-sampling/quantile-function/cdf-quantile-le-iff.md): used to invert $F_{Y \mid X = x}$ on $m(x, E)$, where it is strictly increasing.

The chain of equalities for part 1 uses conditional independence (I.1) and monotonicity (I.2).

## Sources

- R. L. Matzkin, "Nonparametric estimation of nonadditive random functions", *Econometrica* 71(5):1339–1375, 2003, <https://doi.org/10.1111/1468-0262.00452>: Section 3, Assumptions I.1–I.2, equation (3.1) with its derivation and interpretation, and Specification I with equations (3.2)–(3.3).
