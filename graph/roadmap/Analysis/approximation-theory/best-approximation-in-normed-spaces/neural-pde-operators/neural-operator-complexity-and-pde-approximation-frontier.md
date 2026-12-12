# Parametric complexity frontier for neural PDE operators

While approximating generic $r$-times Fréchet-differentiable operators over infinite-dimensional hypercubes suffers an exponential curse of parametric complexity $\exp(c \varepsilon^{-\gamma})$, structured PDE solution operators (Darcy flow, holomorphic parametric elliptic PDEs, and Navier–Stokes) admit algebraic complexity bounds for DeepONet and FNO.

Let $\mathcal{X}$ and $\mathcal{Y}$ be infinite-dimensional Banach function spaces on bounded domains (or $\mathbb{T}^d$).

**(1) Curse of parametric complexity for generic smooth operators (Lanthaler–Stuart).** Let $K \subset \mathcal{X}$ be a compact subset containing an infinite-dimensional hypercube $Q_\alpha$ for some decay parameter $\alpha > 1$. Then for every $r \in \mathbb{N}$ and $\delta > 0$, there exist constants $c, \bar{\varepsilon} > 0$ (depending only on $\alpha, \delta, r$) and an $r$-times Fréchet-differentiable functional $\mathcal{S}^\dagger : K \to \mathbb{R}$ such that approximating $\mathcal{S}^\dagger$ to uniform accuracy $\varepsilon \le \bar{\varepsilon}$ on $K$ by a functional $\mathcal{S}_\varepsilon$ of neural-network type (including DeepONet, PCA-Net, and NOMAD) requires parametric complexity

$$
\operatorname{complexity}(\mathcal{S}_\varepsilon) \ge \exp\!\left(c\, \varepsilon^{-\frac{1}{(\alpha + 1 + \delta) r}}\right).
$$

For discretized Fourier Neural Operators $\mathcal{S}_\varepsilon^{N_\varepsilon}$ on a cube $\Omega \subset \mathbb{R}^d$, achieving uniform error $\le \varepsilon$ requires either parameter size or grid resolution $N_\varepsilon$ to satisfy the same exponential lower bound $\exp(c\, \varepsilon^{-1/((\alpha + 1 + \delta) r)})$.

**(2) Beating the curse on structured PDE operators.** By contrast, when $\mathcal{G}^\dagger$ arises from structured PDE dynamics or holomorphic dependence on input coefficients, neural operators break the curse of parametric complexity with algebraic parameter growth:

- for holomorphic coefficient-to-solution maps of parametric elliptic PDEs, DeepONet achieves accuracy $\varepsilon$ with network size growing algebraically in $\varepsilon^{-1}$ (Lanthaler–Mishra–Karniadakis 2022, Section 4);
- for stationary Darcy flow on $\mathbb{T}^d$ with coefficient smoothness $s > d/2 + m$ (integer $m > d/2 + 1$), a $\Psi$-FNO with $C^3$ activation achieves $H^1$ error $\le C N^{-m}$ with parameter size $\lesssim N^d \log N$ (Kovachki–Lanthaler–Mishra 2021, Theorem 26);
- for incompressible Navier–Stokes flow on $\mathbb{T}^d$ ($d \ge 2$) over bounded smooth trajectories, a $\Psi$-FNO achieves algebraic complexity in $\varepsilon^{-1}$ by emulating pseudo-spectral time stepping (Kovachki–Lanthaler–Mishra 2021, Theorem 32).

## Depends on

- [DeepONet three-component error decomposition bound](deeponet-error-decomposition-bound.md)
- [Fourier Neural Operator universal approximation theorem](fno-universal-approximation-theorem.md)
- [FNO discretization invariance and pseudo-spectral approximation](fno-discretization-invariance-and-aliasing-bound.md)

## Proof depends on

- [DeepONet three-component error decomposition bound](deeponet-error-decomposition-bound.md)
- [FNO discretization invariance and pseudo-spectral approximation](fno-discretization-invariance-and-aliasing-bound.md)

## Expansion

A complete breakdown of this frontier node should separate the following sub-results:

1. Infinite-dimensional hypercube packing lower bounds and neural-network-type complexity reduction for $r$-times Fréchet-differentiable functionals (Lanthaler–Stuart 2026, Section 2).
2. Holomorphic polynomial-chaos / Taylor expansion bounds yielding algebraic DeepONet complexity for elliptic Darcy and pendulum operators (Lanthaler–Mishra–Karniadakis 2022, Section 4).
3. Emulation of pseudo-spectral solvers by $\Psi$-FNO layers for stationary Darcy flow and incompressible Navier–Stokes equations (Kovachki–Lanthaler–Mishra 2021, Section 3, Theorems 26 and 32).
4. HJ-Net error and complexity estimates showing that solution operators of Hamilton–Jacobi equations beat the curse of parametric complexity (Lanthaler–Stuart 2026).

## Sources

- [S. Lanthaler and A. M. Stuart, *The parametric complexity of operator learning*, IMA J. Numer. Anal. 46(2) (2026), 647–712](https://doi.org/10.1093/imanum/draf028), Section 2.
- [N. Kovachki, S. Lanthaler and S. Mishra, *On Universal Approximation and Error Bounds for Fourier Neural Operators*, J. Mach. Learn. Res. 22(290) (2021), 1–76](https://jmlr.org/papers/v22/21-0806.html), Section 3, Theorems 26 and 32.
- [S. Lanthaler, S. Mishra and G. E. Karniadakis, *Error estimates for DeepONets: a deep learning framework in infinite dimensions*, Trans. Math. Appl. 6(1) (2022), tnac001](https://doi.org/10.1093/imatrm/tnac001), Section 4.
