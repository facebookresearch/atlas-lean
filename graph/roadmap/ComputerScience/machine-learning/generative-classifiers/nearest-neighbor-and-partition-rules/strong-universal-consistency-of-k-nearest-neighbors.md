# Strong universal consistency of the k-nearest-neighbor rule

If $k\to\infty$ and $k/n\to0$, the k-nearest neighbor rule in $\mathbb R^d$ is strongly universally consistent, with an exponential bound on the deviation of its risk once $n$ is large for the given distribution.

**Theorem (strong universal consistency of k-NN).** Let $(X,Y)\in\mathbb R^d\times\{0,1\}$ have any distribution for which ties among the distances $\|X-X_i\|$ occur with probability zero, and let $g_n$ be the $k$-nearest neighbor majority vote rule built from $n$ i.i.d. samples, with $L_n=\mathbb P(g_n(X)\ne Y\mid\mathcal D_n)$ its conditional risk. If $k=k_n\to\infty$ and $k_n/n\to0$, then for every $\varepsilon>0$ there is $n_0$, depending on $\varepsilon$, on the distribution and on the sequence $(k_n)$, such that for $n\ge n_0$,

$$
\mathbb P(L_n-L^*>\varepsilon)\le2\exp\!\Big(-\frac{n\varepsilon^2}{72\,\gamma_d^2}\Big),
$$

where $\gamma_d$ is the minimal number of cones of angle $\pi/6$ centered at the origin that cover $\mathbb R^d$. The constant in the exponent is distribution-free; the starting time $n_0$ is not. Consequently $L_n\to L^*$ almost surely for every such distribution.

## Expansion

Reduce to the $L^1$ error of the k-NN regression estimate via the plug-in excess-risk bound. Show $\mathbb E\int|\eta_n-\eta|\,dP_X\to0$ using Stone's theorem; the time $n_0$ at which this mean drops below $\varepsilon/2$ depends on the distribution. Control the fluctuation of $\int|\eta_n-\eta|\,dP_X$ around its mean by McDiarmid's bounded-differences inequality, using the geometric fact that a single point is among the $k$ nearest neighbors of at most $k\gamma_d$ other points; this part has distribution-free constants. Borel–Cantelli then gives almost sure convergence.

## Depends on

- [Bayes optimality, kernel version](../../pac-learning/bayes-optimal-predictor/error-binary-bayes-classifier-le.md)

## Proof depends on

- [Bayes optimality, kernel version](../../pac-learning/bayes-optimal-predictor/error-binary-bayes-classifier-le.md)
- [Stone's theorem on universal consistency of local averaging rules](stone-universal-consistency-theorem.md)
- [Regression error bounds for plug-in classification](../bayes-decision-and-discriminant-analysis/plug-in-regression-error-bounds.md)

## Sources

- L. Devroye, L. Györfi, A. Krzyżak and G. Lugosi, *On the strong universal consistency of nearest neighbor regression function estimates*, Annals of Statistics 22(3) (1994), main theorem. <https://doi.org/10.1214/aos/1176325633>
- L. Devroye, L. Györfi and G. Lugosi, *A Probabilistic Theory of Pattern Recognition*, Springer, Stochastic Modelling and Applied Probability 31 (1996), Chapter 11. <https://doi.org/10.1007/978-1-4612-0711-5>
