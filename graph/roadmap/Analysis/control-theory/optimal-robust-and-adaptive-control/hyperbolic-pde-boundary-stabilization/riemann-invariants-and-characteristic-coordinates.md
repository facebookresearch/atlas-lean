# Riemann invariants and characteristic coordinates for 2×2 hyperbolic systems

Every $2 \times 2$ strictly hyperbolic one-dimensional quasilinear balance law admits local smooth Riemann invariant coordinates $(R_1, R_2)$ that diagonalize the principal transport operator into two scalar advection equations along characteristic speeds.

Let $\Omega \subseteq \mathbb{R}^2$ be an open neighborhood of $y^* \in \mathbb{R}^2$ and let $A \in C^2(\Omega; \mathbb{R}^{2 \times 2})$ have real distinct eigenvalues $\lambda_1(y) < \lambda_2(y)$ on $\Omega$ with $C^2$ left eigenvectors $\ell_1(y), \ell_2(y) \in (\mathbb{R}^2)^*$ and right eigenvectors $r_1(y), r_2(y) \in \mathbb{R}^2$ normalized by $\ell_i(y) r_j(y) = \delta_{ij}$. Then there exist a smaller neighborhood $\Omega_0 \subseteq \Omega$ of $y^*$ and a $C^2$ diffeomorphism $R = (R_1, R_2) : \Omega_0 \to R(\Omega_0) \subseteq \mathbb{R}^2$ (**Riemann invariants** or **characteristic coordinates**) such that:

1. (**Orthogonality to opposite eigenvectors.**) $\nabla R_1(y) \cdot r_2(y) = 0$ and $\nabla R_2(y) \cdot r_1(y) = 0$ for every $y \in \Omega_0$, with $\nabla R_i(y)$ non-zero multiples of $\ell_i(y)$.
2. (**Diagonal transport form.**) A $C^1$ function $y : [0, L] \times [0, T] \to \Omega_0$ solves the balance law $\partial_t y + A(y)\, \partial_x y = S(x, y)$ if and only if $R(x, t) = R(y(x, t))$ solves the diagonal quasilinear system

$$
\partial_t R_1 + \tilde{\lambda}_1(R)\, \partial_x R_1 = \tilde{S}_1(x, R), \qquad \partial_t R_2 + \tilde{\lambda}_2(R)\, \partial_x R_2 = \tilde{S}_2(x, R),
$$

where $\tilde{\lambda}_i(R) = \lambda_i(R^{-1}(R))$ and $\tilde{S}_i(x, R) = \nabla R_i(R^{-1}(R)) \cdot S(x, R^{-1}(R))$.

For $n \ge 3$, local Riemann coordinates need not exist unless each codimension-one distribution $\ker(\ell_i)$ is Frobenius-integrable; in $n = 2$, every non-vanishing 1-form on $\mathbb{R}^2$ admits a local integrating factor (for a concrete physical instance, see [Riemann invariants of shallow water are transported at positive depth](../../../../EarthScience/geophysical-fluid-dynamics/nonlinear-shallow-water-equations/shallow-water-riemann-invariant-transpor.md)).

## Depends on

- [One-dimensional quasilinear hyperbolic balance law on a bounded interval](one-dimensional-quasilinear-hyperbolic-balance-law.md)

## Proof depends on

- [One-dimensional quasilinear hyperbolic balance law on a bounded interval](one-dimensional-quasilinear-hyperbolic-balance-law.md)

## Sources

- [G. Bastin and J.-M. Coron, *Stability and Boundary Stabilization of 1-D Hyperbolic Systems*, Birkhäuser, 2016](https://doi.org/10.1007/978-3-319-32062-5), Chapter 1, Section 1.5.
- [C. M. Dafermos, *Hyperbolic Conservation Laws in Continuum Physics*, 4th ed., Springer, 2016](https://doi.org/10.1007/978-3-662-49451-6), Section 7.3, Theorem 7.3.1.
