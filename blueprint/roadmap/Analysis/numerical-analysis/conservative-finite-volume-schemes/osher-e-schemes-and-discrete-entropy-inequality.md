# Osher's E-schemes and discrete entropy consistency

A consistent three-point numerical flux defines an E-scheme if it is at least as dissipative as Godunov's flux at every pair of states, guaranteeing that all cell-level entropy inequalities hold under a CFL bound and excluding nonphysical expansion shocks.

Let $f \in C^1(\mathbb{R})$ and let $F : \mathbb{R}^2 \to \mathbb{R}$ be a locally Lipschitz consistent numerical flux. The three-point conservative scheme with flux $F$ is an E-scheme (Osher's entropy condition) if for every $u_L, u_R \in \mathbb{R}$ and every $u$ between $u_L$ and $u_R$,

$$
\operatorname{sgn}(u_R - u_L) \bigl( F(u_L, u_R) - f(u) \bigr) \le 0,
$$

which is equivalent to $F(u_L, u_R) \le F^G(u_L, u_R)$ when $u_L \le u_R$ and $F(u_L, u_R) \ge F^G(u_L, u_R)$ when $u_L > u_R$. Then:

1. (**Monotone schemes are E-schemes**) every consistent monotone three-point flux (such as Godunov, Engquist–Osher, and Lax–Friedrichs under its CFL condition $\lambda \max |f'| \le 1$) is an E-scheme, with Godunov's flux being the least dissipative E-scheme;
2. (**Discrete entropy inequality**) under Osher's flux-derivative CFL condition $\lambda \sup_{u, v} (|\partial_1 F(u, v)| + |\partial_2 F(u, v)|) \le 1$ (which implies Tadmor's numerical-viscosity upper bound $\lambda q \le 1$, where $F(u, v) = \tfrac{1}{2}(f(u) + f(v)) - \tfrac{q}{2\lambda}(v - u)$), every E-scheme satisfies discrete cell-entropy inequalities for every convex entropy pair $(U, Q)$, ensuring any bounded bounded-variation limit is the unique Kružkov entropy solution;
3. (**First-order barrier**) every E-scheme is at most first-order accurate on smooth solutions.

## Depends on

- [Variational min-max formula and monotonicity of Godunov's numerical flux](godunov-flux-variational-formula-and-monotonicity.md)
- [Conservative three-point finite-volume scheme and discrete mass conservation](conservative-three-point-finite-volume-scheme.md)

## Proof depends on

- [Variational min-max formula and monotonicity of Godunov's numerical flux](godunov-flux-variational-formula-and-monotonicity.md)

## Sources

- [S. Osher, Riemann solvers, the entropy condition, and difference approximations, *SIAM J. Numer. Anal.* 21 (1984), 217–235](https://doi.org/10.1137/0721016), Definition 2.1 and Theorems 2.1–2.2, pp. 219–226.
- [E. Tadmor, Numerical viscosity and the entropy condition for conservative difference schemes, *Math. Comp.* 43 (1984), 369–381](https://doi.org/10.1090/S0025-5718-1984-0758189-X), Sections 2–3, pp. 371–378.
