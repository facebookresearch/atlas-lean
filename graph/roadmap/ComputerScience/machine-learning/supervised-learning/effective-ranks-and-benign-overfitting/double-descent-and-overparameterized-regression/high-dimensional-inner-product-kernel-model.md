# High-dimensional inner-product kernel model

Liang and Rakhlin's model for kernel interpolation in high dimension. Observe $n$ i.i.d. pairs $(x_i, y_i)$, $1 \le i \le n$, drawn from a distribution $\mu$ on $\Omega \times \mathbb{R}$, where $\Omega \subset \mathbb{R}^d$ is compact; write $\mu$ also for the marginal law of $x$. The regression function $f_*(x) = \mathbb{E}[y \mid x]$ lies in the reproducing kernel Hilbert space $\mathcal{H}$ of a positive definite kernel $K$ on $\Omega$. Let $X \in \mathbb{R}^{n \times d}$ be the matrix with rows $x_1, \dots, x_n$, and let $\Sigma_d = \mathbb{E}_\mu[x x^*]$ be the covariance matrix. The assumptions are:

- **(A.1) High dimensionality.** There are universal constants $c, C \in (0, \infty)$ with $c \le d/n \le C$, and $\|\Sigma_d\|_{\mathrm{op}} \le 1$.
- **(A.2) $(8 + m)$-moments.** The vectors $z_i := \Sigma_d^{-1/2} x_i \in \mathbb{R}^d$, $i = 1, \dots, n$, are i.i.d., and their entries $z_i(k)$, $1 \le k \le d$, are i.i.d. with $\mathbb{E} z_i(k) = 0$, $\operatorname{Var}(z_i(k)) = 1$ and $|z_i(k)| \le C d^{2/(8+m)}$ for some $m > 0$.
- **(A.3) Noise.** There is $\sigma > 0$ with $\mathbb{E}[(f_*(x) - y)^2 \mid x] \le \sigma^2$ for all $x \in \Omega$.
- **(A.4) Nonlinear inner-product kernel.** $K(x, x) \le M$ for all $x \in \Omega$, and $K(x, x') = h(\langle x, x' \rangle / d)$ for a nonlinear function $h \colon \mathbb{R} \to \mathbb{R}$. The source asks $h$ to be "a nonlinear smooth function $h(\cdot)\colon \mathbb{R} \to \mathbb{R}$ in a neighborhood of $0$"; these pages read this as $h$ being infinitely differentiable on $\mathbb{R}$. That gives what El Karoui's linearization uses: $h$ of class $C^3$ near $0$ and of class $C^1$ near $\operatorname{Tr}(\Sigma_d)/d$, a point of $[0, 1]$ by (A.1).

The **curvature constants** of $h$ are

$$
\alpha := h(0) + h''(0) \frac{\operatorname{Tr}(\Sigma_d^2)}{2 d^2}, \qquad \beta := h'(0), \qquad \gamma := h\Bigl(\frac{\operatorname{Tr}(\Sigma_d)}{d}\Bigr) - h(0) - h'(0) \frac{\operatorname{Tr}(\Sigma_d)}{d},
$$

and the **linearized kernel** is

$$
K^{\mathrm{lin}}(X, X) := \gamma I_n + \alpha \mathbf{1}\mathbf{1}^\top + \beta \frac{X X^*}{d} \in \mathbb{R}^{n \times n}, \qquad K^{\mathrm{lin}}(X, x) := \beta \frac{X x}{d} \in \mathbb{R}^{n \times 1} \quad (x \in \Omega),
$$

with $K^{\mathrm{lin}}(x, X)$ its transpose. The coefficient $\alpha$ is that of the rank-one term in El Karoui's linearization, with the factor $\tfrac12$ of the second-order Taylor term. Liang and Rakhlin's Eq. (3.3) prints $\alpha := h(0) + h''(0) \operatorname{Tr}(\Sigma_d^2)/d^2$ without that factor.

## Depends on

None.

## Proof depends on

None.

## Sources

- T. Liang and A. Rakhlin, *Just interpolate: Kernel "Ridgeless" regression can generalize*, The Annals of Statistics 48(3) (2020), 1329–1347, <https://doi.org/10.1214/19-AOS1849>, Section 2.1 (the data and the regression function) and Section 3, assumptions (A.1)–(A.4) and Eqs. (3.1) and (3.3); Section 5.2, Eqs. (5.5)–(5.6) (the linearized kernel).
- N. El Karoui, *The spectrum of kernel random matrices*, The Annals of Statistics 38(1) (2010), 1–50, <https://doi.org/10.1214/08-AOS648>, Theorem 2.1, hypothesis (f) (smoothness of the kernel function near $0$ and near the limit of $\operatorname{trace}(\Sigma_p)/p$) and the coefficient $f(0) + f''(0) \operatorname{trace}(\Sigma_p^2)/(2p^2)$ of $\mathbf{1}\mathbf{1}'$).
