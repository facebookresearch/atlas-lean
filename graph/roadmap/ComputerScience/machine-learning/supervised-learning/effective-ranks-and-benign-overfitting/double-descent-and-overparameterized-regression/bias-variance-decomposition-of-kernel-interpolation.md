# Bias–variance decomposition of kernel interpolation

Let $\Omega$ be a standard Borel space and $n \ge 1$. Let the pairs $(x_i, y_i)$, $1 \le i \le n$, be drawn i.i.d. from a distribution $\mu$ on $\Omega \times \mathbb{R}$ with $\mathbb{E}[y^2] < \infty$ and regression function $f_*(x) = \mathbb{E}[y \mid x]$ in the reproducing kernel Hilbert space $\mathcal{H}$ of a jointly measurable kernel $K$ on $\Omega$, and let $\hat{f}(x) = K_x^* K_X (K_X^* K_X)^{-1} Y$ be the [minimum-RKHS-norm interpolator](minimum-norm-kernel-interpolator.md), on the event that $K(X, X) = K_X^* K_X$ is invertible. Write $\mathbb{E}_{Y \mid X}$ for the expectation over $y_1, \dots, y_n$ given $x_1, \dots, x_n$ and $\|g\|_{L^2_\mu}^2 = \int g^2 \, d\mu(x) \in [0, \infty]$. The integrals below are extended: they may be infinite, since $\mathbb{E}[y^2] < \infty$ does not put the fitted functions in $L^2_\mu$. Then, in $[0, \infty]$,

$$
\mathbb{E}_{Y \mid X} \|\hat{f} - f_*\|_{L^2_\mu}^2 = \mathbf{V} + \mathbf{B},
$$

where the **variance** and the **bias** are

$$
\mathbf{V} := \int \mathbb{E}_{Y \mid X} \bigl| K_x^* K_X (K_X^* K_X)^{-1} (Y - \mathbb{E}[Y \mid X]) \bigr|^2 \, d\mu(x), \qquad
\mathbf{B} := \int \bigl| K_x^* \bigl[ K_X (K_X^* K_X)^{-1} K_X^* - I \bigr] f_* \bigr|^2 \, d\mu(x).
$$

## Depends on

- [Minimum-RKHS-norm kernel interpolator](minimum-norm-kernel-interpolator.md)

## Proof depends on

None.

## Sources

- T. Liang and A. Rakhlin, *Just interpolate: Kernel "Ridgeless" regression can generalize*, The Annals of Statistics 48(3) (2020), 1329–1347, <https://doi.org/10.1214/19-AOS1849>, Section 5.1, Lemma 5.1, Eqs. (5.1)–(5.3).
