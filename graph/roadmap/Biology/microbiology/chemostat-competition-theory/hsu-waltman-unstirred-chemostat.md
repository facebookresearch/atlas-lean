# Hsu-Waltman competition in the unstirred chemostat

In the unstirred chemostat, a species survives alone exactly when a principal eigenvalue is positive, and two competitors coexist at steady state when both single-species states are invadable.

On $x \in (0, 1)$ let $S_t = dS_{xx} - f_u(S)u - f_v(S)v$, $u_t = du_{xx} + f_u(S)u$, $v_t = dv_{xx} + f_v(S)v$, with $d > 0$, boundary conditions $S_x(0, t) = -S^0$, $S_x(1, t) + \gamma S(1, t) = 0$, $u_x(0) = 0$, $u_x(1) + \gamma u(1) = 0$ (same for $v$), $S^0, \gamma > 0$, and increasing Monod uptake $f_u, f_v$. The total $S + u + v$ tends to the washout profile $z(x) = S^0(1 + \gamma - \gamma x)/\gamma$, reducing the system to a competitive system for $(u, v)$.

**Theorem (Hsu and Waltman, 1993).** Species $u$ alone survives if and only if the principal eigenvalue $\lambda_u$ of $d\phi'' + f_u(z(x))\phi = \lambda\phi$ with the above boundary conditions is positive, and then it converges to a unique positive steady state $\hat u$; similarly for $v$. If both semitrivial steady states $(\hat u, 0)$ and $(0, \hat v)$ are linearly unstable, there is a positive coexistence steady state and the system is uniformly persistent; if one is stable and the other unstable, the stable one attracts all solutions with both species present:

$$
\lambda_u > 0,\ \lambda_v > 0,\ \text{both semitrivial states unstable} \implies \text{coexistence steady state exists}.
$$

## Depends on

None.

## Proof depends on

- [Krein–Rutman theorem](../../../Analysis/operator-theory/spectral-theory/krein-rutman.md)
- [Strong maximum principle for uniformly parabolic operators](../../../Analysis/partial-differential-equations/weak-solutions-of-parabolic-equations/parabolic-galerkin-regularity-and-semigroups/strong-maximum-principle-for-parabolic-operators.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. The unstirred chemostat reaction–diffusion model and conservation of total nutrient.
2. Single-species persistence via principal eigenvalues and uniqueness of positive steady states.
3. Two-species competition: semitrivial states, coexistence states and global dynamics via monotone systems.

## Sources

- [S. B. Hsu and P. Waltman, *On a system of reaction-diffusion equations arising from competition in an unstirred chemostat*, SIAM J. Appl. Math. 53 (1993), 1026-1044](https://doi.org/10.1137/0153051)
