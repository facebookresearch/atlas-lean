# Strict stationarity of the causal AR(1) process with i.i.d. innovations

On a probability space, let $(\varepsilon_t)_{t\in\mathbb Z}$ be centered i.i.d. real random variables with common variance $0<\sigma^2<\infty$. Let $\phi\in\mathbb R$ satisfy $|\phi|<1$, including negative and zero values. Take $X_t=\sum_{j\ge0}\phi^j\varepsilon_{t-j}$ to be the causal moving-average sum, set to zero on each sample where the series at time $t$ is not summable. For every $m\ge1$ and $t_1,\ldots,t_m,h\in\mathbb Z$,

$$
(X_{t_1},\ldots,X_{t_m})\ \overset{\mathrm{law}}{=}\ (X_{t_1+h},\ldots,X_{t_m+h}).
$$

This is strict stationarity, meaning equality of the joint laws, not just equality of moments. The joint-law argument uses i.i.d. innovations, not only white-noise second moments.

## Depends on

- [Causal moving-average sum](../../point-processes/causal-ar-1-moving-average-representation/ar1-ma.md)

## Proof depends on

- [Causal moving-average representation of an AR(1) process](../../point-processes/causal-ar-1-moving-average-representation/ar1-ma-representation.md) for almost-sure summability.

## Proof sketch

On real histories $(z_j)_{j\ge0}$ with the product sigma-algebra, use the same filter at every time: take the limit of the finite sums $\sum_{j<N}\phi^j z_j$ where the series converges absolutely and set it to zero otherwise. The absolute-convergence set is measurable, since the nonnegative partial sums of $\sum_j |\phi^j z_j|$ must be bounded; the filter is a pointwise limit of measurable finite sums extended by zero off that set. On the almost-sure summability event it gives the same moving-average sum. For any finite list of times, these identifications hold jointly almost surely.

The two-sided i.i.d. innovation sequence has the same law after a common integer shift: the finite-coordinate cylinder probabilities agree, hence so do the laws on the product sigma-algebra. The map applying the filter to the histories at $t_1,\ldots,t_m$ is measurable. Applying that same map before and after the shift proves equality of the joint laws, including when the histories overlap. No covariance calculation or Gaussian assumption is needed.

## Sources

- Wei Biao Wu, [*Nonlinear system theory: Another look at dependence*](https://www.stat.uchicago.edu/~wbwu/papers/0506715102v1.pdf), *PNAS* 102(40) (2005), 14150–14154, doi:10.1073/pnas.0506715102. Equation [1] and the paragraph after it (p. 14150) give stationarity for a common measurable causal function of i.i.d. innovations; “Linear Processes,” equation [6] (p. 14151), gives the one-sided linear-filter form. The proof sketch spells out the joint-law and measurability steps for the geometric filter here.
