# Casten-Holland and Matano theorem: no stable nonconstant equilibria of scalar reaction-diffusion on convex domains

On a bounded convex domain with Neumann boundary conditions, every nonconstant equilibrium of a scalar reaction–diffusion equation $u_t = D\Delta u + f(u)$ is linearly unstable, so stable steady states are spatially constant.

Let $\Omega \subset \mathbb{R}^n$, $n \ge 1$, be a bounded convex domain with $C^2$ boundary and outward unit normal $\nu$, let $D > 0$ and $f \in C^1(\mathbb{R})$. Let $u \in C^2(\overline{\Omega})$ solve $D\Delta u + f(u) = 0$ in $\Omega$ with $\partial_\nu u = 0$ on $\partial\Omega$, and let $\lambda_1$ be the principal eigenvalue of the Neumann problem $-D\Delta\phi - f'(u)\phi = \lambda\phi$ in $\Omega$, $\partial_\nu\phi = 0$ on $\partial\Omega$.

**Theorem (Casten–Holland 1978; Matano 1979).** Under the hypotheses above, if $u$ is not constant then

$$
\lambda_1 = \min_{\phi \in H^1(\Omega) \setminus \{0\}} \frac{\int_\Omega \left( D\lvert\nabla\phi\rvert^2 - f'(u)\phi^2 \right) dx}{\int_\Omega \phi^2 \, dx} < 0 ,
$$

so $u$ is linearly unstable. The proof inserts $\phi = \partial_{x_i}u$ into the quotient and sums over $i$; convexity gives $\partial_\nu \lvert\nabla u\rvert^2 \le 0$ on $\partial\Omega$, hence $\lambda_1 \le 0$, and simplicity of the principal eigenvalue with a positive eigenfunction excludes $\lambda_1 = 0$. Constant equilibria are not covered, and convexity cannot be dropped.

## Depends on

None.

## Proof depends on

- [Courant–Fischer min–max, lower-bound form](../../../../Analysis/operator-theory/eigenvalue-inequalities/courant-fischer-min-max-theorem/exists-unit-ge-of-submodule.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Neumann linearization at an equilibrium and the variational formula for its principal eigenvalue
2. Bochner identity for $\partial_{x_i}u$ and the sign of $\partial_\nu\lvert\nabla u\rvert^2$ on convex boundaries
3. Strict inequality $\lambda_1 < 0$ from simplicity and positivity of the principal eigenfunction

## Sources

- [R. G. Casten and C. J. Holland, *Instability results for reaction diffusion equations with Neumann boundary conditions*, J. Differential Equations 27 (1978), 266-273](https://doi.org/10.1016/0022-0396(78)90033-5)
- [H. Matano, *Asymptotic Behavior and Stability of Solutions of Semilinear Diffusion Equations*, Publ. RIMS Kyoto Univ. 15 (1979), 401-454](https://doi.org/10.2977/prims/1195188180)
