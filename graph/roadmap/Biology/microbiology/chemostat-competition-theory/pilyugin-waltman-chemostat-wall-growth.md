# Pilyugin-Waltman dynamics of the simple chemostat with wall growth

A chemostat species that can attach to the vessel wall persists at dilution rates above the planktonic washout threshold; either washout or a unique positive equilibrium is globally stable.

Let $S' = D(S^0 - S) - \gamma^{-1}f(S)(u + w)$, $u' = (f(S) - D - \alpha)u + \beta w$, $w' = \alpha u + (f(S) - \beta)w$, where $u$ and $w$ are planktonic and wall-attached biomass, $D, S^0, \gamma, \alpha, \beta > 0$ (attachment and detachment rates; wall cells are not washed out), and $f \in C^1$ increasing with $f(0) = 0$. Let $J_0 = \begin{pmatrix} f(S^0) - D - \alpha & \beta \\ \alpha & f(S^0) - \beta \end{pmatrix}$ be the linearization of the biomass equations at washout.

**Theorem (Pilyugin and Waltman, 1999).** If the stability modulus $s(J_0) \le 0$, the washout equilibrium $(S^0, 0, 0)$ is globally asymptotically stable; if $s(J_0) > 0$, there is a unique positive equilibrium, which is globally asymptotically stable for all solutions with $u(0) + w(0) > 0$:

$$
s(J_0) > 0 \implies \lim_{t \to \infty}(S, u, w) = (S^*, u^*, w^*) \in (0, \infty)^3.
$$

Since $s(J_0) > 0$ can hold even when $f(S^0) < D$, wall growth allows persistence above the classical washout threshold.

## Depends on

None.

## Proof depends on

- [Perron–Frobenius theorem for primitive nonnegative matrices](../../../LinearAlgebra/special-matrices/perron-frobenius-theorem/perron-frobenius-for-primitive-nonnegative-matri.md)
- [LaSalle's invariance principle](../../../Dynamics/smooth-dynamics/lasalle-s-invariance-principle/lasalle.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Chemostat model with planktonic and wall-attached subpopulations.
2. Equilibria and the washout threshold given by the stability modulus of the quasi-positive matrix J_0.
3. Global stability of washout or of the positive equilibrium by monotone-system and Lyapunov arguments.

## Sources

- [S. S. Pilyugin and P. Waltman, *The simple chemostat with wall growth*, SIAM J. Appl. Math. 59 (1999), 1552-1572](https://doi.org/10.1137/s0036139997326181)
