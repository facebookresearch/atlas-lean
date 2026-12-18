# Kishimoto-Weinberger theorem on spatial homogeneity of stable equilibria of cooperative systems on convex domains

For cooperative, irreducible reaction–diffusion systems on a convex domain with Neumann data, every nonconstant equilibrium is unstable, so diffusion-driven patterns need non-cooperative kinetics or nonconvex geometry.

Let $\Omega \subset \mathbb{R}^n$ be a bounded convex domain with smooth boundary, $m \ge 1$, $D = \operatorname{diag}(d_1, \dots, d_m)$ with $d_i > 0$, and $F \in C^1(\mathbb{R}^m; \mathbb{R}^m)$ cooperative, $\partial F_i / \partial u_j \ge 0$ for $i \ne j$. Let $u \in C^2(\overline{\Omega}; \mathbb{R}^m)$ solve $D\Delta u + F(u) = 0$ with $\partial_\nu u = 0$, and assume the Jacobian matrix $F'(u(x))$ is irreducible for every $x \in \overline{\Omega}$.

**Theorem (Kishimoto–Weinberger 1985).** Under the hypotheses above, if $u$ is not constant then the linearized operator $L = D\Delta + F'(u(x))$ with Neumann conditions has a principal eigenvalue $\mu_1 > 0$ with a componentwise positive eigenfunction:

$$
D\Delta\phi + F'(u)\phi = \mu_1 \phi \ \text{in } \Omega, \qquad \partial_\nu\phi = 0 \ \text{on } \partial\Omega, \qquad \phi > 0, \quad \mu_1 > 0 .
$$

Hence every stable equilibrium is spatially constant. Cooperativity and irreducibility give a principal eigenvalue by positive-operator theory, and the derivatives $\partial_{x_i}u$ serve as test directions as in the scalar case.

## Depends on

None.

## Proof depends on

- [Krein–Rutman theorem for $C(K)$](../../../../Analysis/operator-theory/spectral-theory/krein-rutman.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Cooperative irreducible systems and existence of the principal eigenvalue
2. Convex-domain boundary inequality for the derivatives of the equilibrium
3. Comparison with the principal eigenfunction yielding a positive growth rate

## Sources

- [K. Kishimoto and H. F. Weinberger, *The spatial homogeneity of stable equilibria of some reaction-diffusion systems on convex domains*, J. Differential Equations 58 (1985), 15-21](https://doi.org/10.1016/0022-0396(85)90020-8)
