# High-dimensional generalization of minimum-norm kernel interpolation

In high dimension $d \asymp n$, minimum-RKHS-norm interpolation with a smooth inner-product kernel admits a data-dependent excess-risk upper bound driven by an implicit ridge constant $h(\tau) - h(0) - h'(0)\tau$ where $\tau = \operatorname{tr}(\Sigma)/d$.

Let $x_1, \dots, x_n \in \mathbb{R}^d$ be i.i.d. mean-zero covariates with covariance $\Sigma$ and inner-product kernel $K(x, x') = h(\langle x, x' \rangle / d)$ satisfying Liang and Rakhlin's Assumptions (A.1)–(A.4): proportional dimension $c \le d / n \le C$ with $\|\Sigma\|_{\mathrm{op}} \le 1$; finite $(8 + m)$-th moments with bounded entry conditions; conditional noise variance at most $\sigma^2$; bounded kernel $K \le M$; and $h$ smooth near $0$ and near $\tau = \operatorname{tr}(\Sigma) / d$ with $h'(0) > 0$ and strictly positive implicit ridge parameter

$$
\gamma_{\mathrm{imp}} = h(\tau) - h(0) - h'(0)\, \tau > 0.
$$

Define the rank-one coefficient $\alpha = h(0) + h''(0) \operatorname{tr}(\Sigma^2) / d^2$ and linear slope $\beta = h'(0) > 0$. Consider the minimum-RKHS-norm (ridgeless) kernel interpolator $\hat{f}(x) = K(x, X) K(X, X)^{-1} y$ fitting $y_i = f^*(x_i) + \varepsilon_i$ with $\|f^*\|_{\mathcal{H}_K} < \infty$. Under Theorem 1, the Gram matrix $K(X, X)$ concentrates in operator norm around the linearized matrix $K^{\mathrm{lin}}$ given by $\alpha \mathbf{1}\mathbf{1}^\top + \beta X X^\top / d + \gamma_0 I_n$ ($\gamma_0 = \gamma_{\mathrm{imp}}$), yielding a high-probability data-dependent upper bound on the out-of-sample excess risk of $\hat{f}$ governed by $\alpha / \beta$, $\gamma_{\mathrm{imp}} / \beta$, the empirical spectrum of $\frac{1}{d} X X^\top$, and $\|f^*\|_{\mathcal{H}_K}$.

## Depends on

- [Kernel ridge regression fit](../../../../../Analysis/hilbert-spaces/representer-theorem/kernel-ridge-fit.md)
- [Minimum-norm ridgeless linear regression estimator](minimum-norm-interpolating-linear-estimator.md)

## Proof depends on

- [Kernel ridge regression fit](../../../../../Analysis/hilbert-spaces/representer-theorem/kernel-ridge-fit.md)
- [Minimum-norm ridgeless linear regression estimator](minimum-norm-interpolating-linear-estimator.md)

## Expansion

A complete expansion formalizes the kernel linearization of Liang and Rakhlin (2020):

1. **El Karoui-type entrywise Taylor expansion of $K(X, X)$ (Proposition 1).** Show under Assumptions (A.1)–(A.4) that $K(X, X)$ concentrates in operator norm around $K^{\mathrm{lin}}$ (equal to $\alpha \mathbf{1}\mathbf{1}^\top + \beta X X^\top / d + \gamma_0 I_n$, $\gamma_0 = \gamma_{\mathrm{imp}}$) with $\alpha = h(0) + h''(0) \operatorname{tr}(\Sigma^2)/d^2$.
2. **Data-dependent bias and variance bounds (Theorem 1).** Bound the RKHS interpolation variance via resolvent comparison in terms of the trace $\operatorname{tr}((M' + \tilde{\gamma} I_n)^{-2} M')$ where $M' = X X^\top / d + (\alpha / \beta) \mathbf{1}\mathbf{1}^\top$ and $\tilde{\gamma} = \gamma_{\mathrm{imp}} / \beta$.
3. **Spectral-decay corollaries.** Deduce explicit vanishing-risk rates when the eigenvalues of $\Sigma$ decay polynomially.

## Sources

- T. Liang and A. Rakhlin, *Just interpolate: kernel "ridgeless" regression can generalize*, The Annals of Statistics 48(3) (2020), 1329–1347, Theorem 1 and Proposition 1. <https://doi.org/10.1214/19-AOS1849>
