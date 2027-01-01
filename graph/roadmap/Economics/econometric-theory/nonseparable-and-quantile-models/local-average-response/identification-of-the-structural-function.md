# Identification of a monotone nonseparable function with an endogenous regressor

Consider an observed outcome $y$, an observed, continuously distributed regressor $x$, an observed vector $z$, and a vector of unobservables $\varepsilon$ that may depend on $x$. Suppose:

1. there are a function $m$ of the regressor and a scalar index $e$, and a real function $\Upsilon$, not necessarily known, such that $y = m(x, e)$ with $e = \Upsilon(\varepsilon)$;
2. for every $x$, $m(x, e)$ is strictly increasing in $e$;
3. for some value $\bar x$ and all $e$, $m(\bar x, e) = e$;
4. for every value $\tilde x$ there are values $\tilde z, \tilde z'$ of $z$ with $f(e \mid \tilde x, \tilde z) = f(e \mid \bar x, \tilde z')$;
5. for all $x, z$, the conditional density $f(e \mid x, z)$ is strictly positive everywhere.

**Theorem.** The function $m(x, e)$ is identified on the support of $(x, e)$, and the conditional distribution $F_{e \mid x}$ is identified on $\mathbb{R}$, from the distributions of $y$ given $(x, z)$ and of $y$ given $x$. Explicitly, with $\tilde z, \tilde z'$ as in hypothesis 4 for $\tilde x = x$,

$$
m(x, e) = F^{-1}_{y \mid x, \tilde z}\bigl(F_{y \mid \bar x, \tilde z'}(e)\bigr), \qquad F_{e \mid x}(e) = F_{y \mid x}(m(x, e)).
$$

## Depends on

None: the statement uses only conditional distribution functions and densities, introduced above.

## Proof depends on

- [The quantile function as a generalized inverse of the cdf](../../../../Probability/distributions/distribution-functions/quantile-function-and-inverse-transform-sampling/quantile-function/cdf-quantile-le-iff.md): inversion of $F_{y \mid x, z}$, strictly increasing by hypotheses 2 and 5.

The source's proof (Appendix A) combines monotonicity, the normalization at $\bar x$ and hypothesis 4.

## Sources

- J. G. Altonji and R. L. Matzkin, "Cross section and panel data estimators for nonseparable models with endogenous regressors", *Econometrica* 73(4):1053–1102, 2005, <https://doi.org/10.1111/j.1468-0262.2005.00609.x>: Section 4, Assumptions 4.1–4.5 and Theorem 4.1, with the formulas stated before the theorem (proof in Appendix A, not reread).
