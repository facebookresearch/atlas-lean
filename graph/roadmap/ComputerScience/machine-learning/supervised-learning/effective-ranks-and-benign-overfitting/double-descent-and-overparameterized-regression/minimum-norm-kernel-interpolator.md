# Minimum-RKHS-norm kernel interpolator

Let $\mathcal{H}$ be a reproducing kernel Hilbert space of functions $\Omega \to \mathbb{R}$ on a set $\Omega$, with norm $\|\cdot\|_{\mathcal{H}}$ and positive definite kernel $K$, and let $(x_1, y_1), \dots, (x_n, y_n) \in \Omega \times \mathbb{R}$. Write $X$ for the list of points $x_1, \dots, x_n$, $Y = (y_1, \dots, y_n)$, $K(X, X) = [K(x_i, x_j)]_{i,j} \in \mathbb{R}^{n \times n}$ for the kernel Gram matrix and $K(x, X) = [K(x, x_1), \dots, K(x, x_n)] \in \mathbb{R}^{1 \times n}$ for $x \in \Omega$.

When $Y$ is in the range of $K(X, X)$, the **minimum-RKHS-norm interpolator** is the unique function of smallest norm among those that interpolate the data,

$$
\hat{f} = \operatorname*{arg\,min}_{f \in \mathcal{H}} \|f\|_{\mathcal{H}} \quad \text{subject to} \quad f(x_i) = y_i \ \text{ for all } i.
$$

Otherwise no function in $\mathcal{H}$ interpolates the data, for instance when $x_1 = x_2$ and $y_1 \ne y_2$. When $K(X, X)$ is invertible, the minimizer exists for every $Y$ and is given in closed form by

$$
\hat{f}(x) = K(x, X) \, K(X, X)^{-1} Y, \qquad x \in \Omega.
$$

Let $K_x \colon \mathbb{R} \to \mathcal{H}$ be the linear map $c \mapsto c\,K(\cdot, x)$. Its value $K_x(1) = K(\cdot, x)$ is the representer of evaluation at $x$, so that $f(x) = \langle K_x(1), f \rangle_{\mathcal{H}} = K_x^* f$. With $K_X \colon \mathbb{R}^n \to \mathcal{H}$ the [kernel expansion](../../../../../Analysis/hilbert-spaces/representer-theorem/kernel-expansion.md) $c \mapsto \sum_i c_i K_{x_i}(1)$, one has $K_X^* K_X = K(X, X)$, and the closed form reads $\hat{f}(x) = K_x^* K_X (K_X^* K_X)^{-1} Y$.

## Depends on

- [Kernel Gram matrix](../../../../../Analysis/hilbert-spaces/representer-theorem/kernel-gram.md)
- [Kernel expansion map centered at the sample points](../../../../../Analysis/hilbert-spaces/representer-theorem/kernel-expansion.md)

## Proof depends on

- [Projection onto Riesz representers does not increase the norm](../../../../../Analysis/hilbert-spaces/representer-theorem/exists-mem-span-values-eq-norm-le.md)

## Related topics

- [Kernel ridge regression fit](../../../../../Analysis/hilbert-spaces/representer-theorem/kernel-ridge-fit.md)

## Sources

- T. Liang and A. Rakhlin, *Just interpolate: Kernel "Ridgeless" regression can generalize*, The Annals of Statistics 48(3) (2020), 1329–1347, <https://doi.org/10.1214/19-AOS1849>, Section 2.1, Eqs. (2.1)–(2.2), p. 1331, and the notation of Section 2.2 (the maps $K_x$ and $K_X$).
