# Lagrangian distributions $I^m(X, \Lambda)$

Let $X$ be a smooth $n$-dimensional manifold ($n \ge 1$) and $\Lambda \subseteq T^*X \setminus 0$ a closed embedded conic Lagrangian submanifold. The space $I^m(X, \Lambda)$ of Lagrangian (Fourier integral) distributions of order $m \in \mathbb{R}$ consists of distributions locally represented by oscillatory integrals with nondegenerate phases parametrizing $\Lambda$.

Fix a real order $m \in \mathbb{R}$ (with standard symbol parameters $\rho = 1, \delta = 0$). A distribution $u \in \mathcal{D}'(X)$ belongs to $I^m(X, \Lambda)$ if it can be written as a locally finite sum $u = u_0 + \sum_j u_j$ with $u_0 \in C^\infty(X)$ and each $u_j$ supported in a coordinate chart $U_j$ where it equals an oscillatory integral

$$
u_j(x) = \int_{\mathbb{R}^{N_j}} e^{i \varphi_j(x, \theta)} a_j(x, \theta)\,d\theta,
$$

in which $\varphi_j$ is a nondegenerate phase function on a conic open set $\Gamma_j \subseteq U_j \times (\mathbb{R}^{N_j} \setminus \{0\})$ parametrizing an open subset of $\Lambda$, and $a_j \in S^{m + (n - 2N_j)/4}_{1,0}(U_j \times \mathbb{R}^{N_j})$ has conic support in $\Gamma_j$.

The order shift $(n - 2N_j)/4$ makes $I^m(X, \Lambda)$ invariant under changing the phase function and the number of phase variables $N_j$ (by stationary phase in redundant variables). Every $u \in I^m(X, \Lambda)$ satisfies $\mathrm{WF}(u) \subseteq \Lambda$, and when $\Lambda = N^*Y \setminus 0$ is a conormal bundle, $I^m(X, N^*Y \setminus 0)$ consists of conormal distributions along $Y$.

## Depends on

- [Nondegenerate phase functions and local parametrization of conic Lagrangians](nondegenerate-phase-functions-and-parametrization.md)
- [Hörmander symbol classes $S^m_{\rho,\delta}$](../pseudodifferential-calculus/hormander-symbol-classes.md)
- [Wavefront set of an oscillatory integral](../../distributions/wavefront-sets/wavefront-set-of-oscillatory-integrals.md)

## Proof depends on

- [Nondegenerate phase functions and local parametrization of conic Lagrangians](nondegenerate-phase-functions-and-parametrization.md)
- [Regularization and singular support of oscillatory integrals](../../distributions/oscillatory-integrals-and-kernels/oscillatory-integral-regularization-and-sing-supp.md)
- [Wavefront set of an oscillatory integral](../../distributions/wavefront-sets/wavefront-set-of-oscillatory-integrals.md)

## Sources

- Lars Hörmander, *The Analysis of Linear Partial Differential Operators IV: Fourier Integral Operators*, Classics in Mathematics, Springer, 2009, Definition 25.1.1 and Section 25.1, [DOI: 10.1007/978-3-642-00136-9](https://doi.org/10.1007/978-3-642-00136-9).
- Lars Hörmander, "Fourier integral operators. I", *Acta Mathematica* **127** (1971), 79–183, Section 3.2, [DOI: 10.1007/bf02392052](https://doi.org/10.1007/bf02392052).
