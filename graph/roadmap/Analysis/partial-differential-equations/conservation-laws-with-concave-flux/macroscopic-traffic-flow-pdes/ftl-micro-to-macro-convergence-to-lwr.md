# Micro-to-macro convergence of Follow-the-Leader dynamics to the LWR equation

Along the dyadic atomizations $N_n = 2^n$ of a bounded, compactly supported initial density, the discretised densities of the Follow-the-Leader model converge a.e. and in $L^1_{\mathrm{loc}}$ to the unique Kružkov entropy solution of $\partial_t \rho + \partial_x(\rho\, v(\rho)) = 0$.

Let $v \in C^1([0, \infty))$ be strictly decreasing with $v(0) = v_{\max} \in \mathbb{R}$. Let $\bar{\rho} \in L^\infty(\mathbb{R})$ be nonnegative with compact support and $L = \int_{\mathbb{R}} \bar{\rho} > 0$, and assume that either $\bar{\rho} \in \mathrm{BV}(\mathbb{R})$ or the map $\rho \mapsto \rho\, v'(\rho)$ is nonincreasing on $[0, \infty)$. Let $[\bar{x}_{\min}, \bar{x}_{\max}]$ be the convex hull of the support of $\bar{\rho}$. For $n \in \mathbb{N}$ set $N_n = 2^n$, $\ell_n = 2^{-n} L$, $\bar{x}^n_0 = \bar{x}_{\min}$ and

$$
\bar{x}^n_i = \sup\left\{x \in \mathbb{R} : \int_{\bar{x}^n_{i-1}}^{x} \bar{\rho}(y)\, dy < \ell_n\right\} \qquad (1 \le i \le N_n).
$$

Let $(x^n_0, \dots, x^n_{N_n})$ solve the Follow-the-Leader system with $N = N_n$, $\ell = \ell_n$ and initial positions $\bar{x}^n_i$, let $\hat{\rho}^n$ be its discretised density and $\tilde{\rho}^n$ its empirical measure, and let $\rho$ be the unique Kružkov entropy solution of $\partial_t \rho + \partial_x(\rho\, v(\rho)) = 0$ with $\rho(0, \cdot) = \bar{\rho}$. Then, as $n \to \infty$:

1. $\hat{\rho}^n \to \rho$ almost everywhere and in $L^1_{\mathrm{loc}}([0, \infty) \times \mathbb{R})$;
2. $\tilde{\rho}^n \to \rho$ in $L^1_{\mathrm{loc}}([0, \infty); d_{L,1})$, where for nonnegative compactly supported measures $\mu_1, \mu_2$ of mass $L$, $d_{L,1}(\mu_1, \mu_2) = \|F_{\mu_1} - F_{\mu_2}\|_{L^1(\mathbb{R})}$ with $F_\mu(x) = \mu((-\infty, x])$; equivalently $d_{L,1}(\mu_1, \mu_2) = L\, W_1(\mu_1 / L, \mu_2 / L)$ with $W_1$ the 1-Wasserstein distance.

## Depends on

- [Follow-the-Leader microscopic traffic ODE model](follow-the-leader-microscopic-traffic-model.md)
- [Discrete maximum principle and total-variation bound for the Follow-the-Leader model](ftl-discrete-maximum-principle-and-bv-bounds.md)
- [Kružkov entropy solution of a multidimensional scalar conservation law](../../riemann-problem-for-hyperbolic-systems/scalar-conservation-laws-and-entropy-solutions/kruzkov-entropy-solution.md)
- [Kružkov L¹ contraction, comparison principle and uniqueness theorem](../../riemann-problem-for-hyperbolic-systems/scalar-conservation-laws-and-entropy-solutions/kruzkov-l1-contraction-and-uniqueness.md)
- [Wasserstein distance of order $p$](../../../../MeasureTheory/optimal-transport/wasserstein-distances/wasserstein-distance/wasserstein.md)

## Proof depends on

- [Discrete maximum principle and total-variation bound for the Follow-the-Leader model](ftl-discrete-maximum-principle-and-bv-bounds.md)
- [Kružkov L¹ contraction, comparison principle and uniqueness theorem](../../riemann-problem-for-hyperbolic-systems/scalar-conservation-laws-and-entropy-solutions/kruzkov-l1-contraction-and-uniqueness.md)
- [Wasserstein distance of order $p$](../../../../MeasureTheory/optimal-transport/wasserstein-distances/wasserstein-distance/wasserstein.md)

## Sources

- [M. Di Francesco and M. D. Rosini, Rigorous derivation of nonlinear scalar conservation laws from follow-the-leader type models via many particle limit, *Arch. Ration. Mech. Anal.* 217 (2015), 831–871](https://doi.org/10.1007/s00205-015-0843-4), Definition 2.1, Theorem 2.1, eqs. (2.13)–(2.20) and Theorem 2.3 (numbering of arXiv:1404.7062v2).
