# Gauss–Lobatto pseudospectral collocation and covector mapping

Discretizing an optimal control problem at the $N + 1$ Legendre–Gauss–Lobatto (LGL) nodes with differentiation matrix $D$ and quadrature weights $w_k > 0$ satisfies an exact summation-by-parts identity, mapping NLP defect multipliers $\Lambda_k$ directly to discrete Pontryagin costates $\lambda_k = \Lambda_k / w_k$.

Let $-1 = \tau_0 < \tau_1 < \dots < \tau_N = 1$ be the $N + 1$ **Legendre–Gauss–Lobatto (LGL) nodes** (roots of $(1 - \tau^2)P'_N(\tau) = 0$) with positive quadrature weights $w_k > 0$ and Lagrange differentiation matrix $D_{kj} = L'_j(\tau_k)$ ($0 \le k, j \le N$). Rescaling $t = \frac{T}{2}(\tau + 1) \in [0, T]$ ($T > 0$), the **LGL pseudospectral NLP** minimizes

$$
J_N = \Phi(x_N) + \frac{T}{2}\sum_{k=0}^N w_k \ell(x_k, u_k)
$$

subject to the initial state constraint $x_0 = x^{\mathrm{init}}$ and the $N + 1$ collocation defects

$$
\sum_{j=0}^N D_{kj} x_j - \frac{T}{2} f(x_k, u_k) = 0 \qquad (k = 0, \dots, N).
$$

**Theorem (LGL covector mapping; Fahroo–Ross, 2001).** Let $(x_k^\star, u_k^\star)_{k=0}^N$ be a smooth KKT stationary point of the LGL nonlinear program with initial-condition multiplier $\nu \in \mathbb{R}^n$ and defect multipliers $\Lambda_k \in \mathbb{R}^n$ ($k = 0, \dots, N$). Write $\ell_k = \ell(x_k^\star, u_k^\star)$, $f_k = f(x_k^\star, u_k^\star)$, and define scaled discrete costates $\lambda_k = \Lambda_k / w_k$ ($w_k > 0$). Using the exact LGL summation-by-parts identity

$$
w_k D_{kj} + w_j D_{jk} = \delta_{kN}\delta_{jN} - \delta_{k0}\delta_{j0},
$$

the discrete KKT stationarity equations are equivalent to:

1. **Discrete Pontryagin control stationarity.** For all $k = 0, \dots, N$,

    $$
    \nabla_u \ell_k + (\partial_u f_k)^\top \lambda_k = 0.
    $$

2. **Interior discrete adjoint equations.** For every interior node $j \in \{1, \dots, N - 1\}$,

    $$
    \sum_{k=0}^N D_{jk} \lambda_k = -\frac{T}{2}\big(\nabla_x \ell_j + (\partial_x f_j)^\top \lambda_j\big).
    $$

3. **Boundary costate closure.** At the initial node $j = 0$ and terminal node $j = N$,

    $$
    \lambda_0 = \nu - w_0 \left(\sum_{k=0}^N D_{0k}\lambda_k + \frac{T}{2}\big(\nabla_x \ell_0 + (\partial_x f_0)^\top \lambda_0\big)\right),
    $$

    $$
    \lambda_N = \nabla \Phi(x_N^\star) + w_N \left(\sum_{k=0}^N D_{Nk}\lambda_k + \frac{T}{2}\big(\nabla_x \ell_N + (\partial_x f_N)^\top \lambda_N\big)\right).
    $$

**Proof.** Form the NLP Lagrangian

$$
\mathcal{L} = \Phi(x_N) + \frac{T}{2}\sum_{k=0}^N w_k \ell(x_k, u_k) - \sum_{k=0}^N \Lambda_k^\top \left(\sum_{j=0}^N D_{kj} x_j - \frac{T}{2} f(x_k, u_k)\right) - \nu^\top(x_0 - x^{\mathrm{init}}).
$$

Setting $\nabla_{u_k}\mathcal{L} = 0$ and dividing by $\frac{T}{2} w_k > 0$ gives part 1. Setting $\nabla_{x_j}\mathcal{L} = 0$ with $\Lambda_k = w_k \lambda_k$ gives

$$
\delta_{jN}\nabla\Phi(x_N^\star) - \delta_{j0}\nu + \frac{T}{2} w_j \big(\nabla_x \ell_j + (\partial_x f_j)^\top \lambda_j\big) - \sum_{k=0}^N w_k D_{kj} \lambda_k = 0.
$$

Exactness of $(N+1)$-node LGL quadrature for polynomials of degree $\le 2N - 1$ together with integration by parts on the Lagrange basis $L_k, L_j$,

$$
\int_{-1}^1 \big(L_k(\tau) L'_j(\tau) + L'_k(\tau) L_j(\tau)\big)\,d\tau = L_k(1)L_j(1) - L_k(-1)L_j(-1) = \delta_{kN}\delta_{jN} - \delta_{k0}\delta_{j0},
$$

proves the summation-by-parts identity. Substituting it into $\sum_k w_k D_{kj}\lambda_k$ gives

$$
\sum_{k=0}^N w_k D_{kj}\lambda_k = -w_j\sum_{k=0}^N D_{jk}\lambda_k + \delta_{jN}\lambda_N - \delta_{j0}\lambda_0.
$$

Dividing by $w_j > 0$ for $1 \le j \le N - 1$ yields part 2, while solving for $\lambda_0$ at $j = 0$ and $\lambda_N$ at $j = N$ yields part 3.

## Depends on

- [Interpolatory quadrature rules](../../../../Analysis/numerical-analysis/quadrature-interpolation-and-differentiation/numerical-quadrature/interpolatory-quadrature.md)

## Proof depends on

- [Interpolatory quadrature rules](../../../../Analysis/numerical-analysis/quadrature-interpolation-and-differentiation/numerical-quadrature/interpolatory-quadrature.md)

## Background

- [Trapezoidal and Hermite–Simpson direct collocation](trapezoidal-and-hermite-simpson-direct-collocation.md): fixed-order piecewise-polynomial collocation alternative.
- [Chebyshev spectral differentiation matrix](../../../../Analysis/numerical-analysis/quadrature-interpolation-and-differentiation/spectral-collocation-methods/chebyshev-spectral-differentiation-matrix.md): related orthogonal-polynomial spectral differentiation.

## Sources

- F. Fahroo and I. M. Ross, *Costate Estimation by a Legendre Pseudospectral Method*, Journal of Guidance, Control, and Dynamics 24(2) (2001), 270–277, [doi:10.2514/2.4709](https://doi.org/10.2514/2.4709), Legendre–Gauss–Lobatto pseudospectral collocation and covector mapping.
- D. Garg, M. Patterson, W. W. Hager, A. V. Rao, D. A. Benson, and G. T. Huntington, *A Unified Framework for the Numerical Solution of Optimal Control Problems Using Pseudospectral Methods*, Automatica 46(11) (2010), 1843–1851, [doi:10.1016/j.automatica.2010.06.048](https://doi.org/10.1016/j.automatica.2010.06.048), unified framework and endpoint costate defect analysis for pseudospectral optimal control.
