# Holomorphic functions are infinitely differentiable

Let $G \subseteq \mathbb{C}$ be a region (a connected open set) and let $f : G \to \mathbb{C}$ be complex-differentiable at every point of $G$: at each $z_0 \in G$ the difference quotient $(f(z) - f(z_0))/(z - z_0)$ has a limit $f'(z_0)$ as $z \to z_0$. Then:

1. $f$ is infinitely differentiable in $G$: the complex derivatives $f', f'', f''', \dots$, and so $f^{(n)}$ for every $n \ge 1$, exist at every point of $G$;
2. writing $z = x + iy$ and regarding $f$ as a function of the two real variables $x, y$, all partial derivatives of $f$ of every order with respect to $x$ and $y$ exist and are continuous on $G$.

## Depends on

- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Connected space](../../../../Topology/general-topology/connectedness/connected-space.md): connectedness of the subspace $G$.
- [Topological space](../../../../Topology/topological-spaces/topological-space.md): open sets.
- [Partial derivative along a coordinate axis](../../../real-functions/multivariable-calculus/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv.md): coordinate differentiation of the real components where the derivatives exist.

## Proof depends on

- [A function holomorphic on a closed disc is the sum of its Cauchy power series](differentiable-on-has-f-power-series-on-ball.md)
- [Complex differentiability implies the Cauchy–Riemann equations](../cauchy-riemann-equations/cauchy-riemann-equations-at-a-point.md)
- [Holomorphic functions of several variables are smooth](../../several-complex-variables/regularity-of-holomorphic-functions-of-several-v/cont-diff-on-infty-of-differentiable-on.md)

## Expansion

Attach Cauchy's integral formula for the first two derivatives and the coordinate Cauchy–Riemann identities (Lebl, Theorem 3.3.4, pp. 74–75, and Proposition 2.1.4, p. 28).

- Prove that a convergent complex power series is infinitely complex differentiable, term by term (Lebl, 2026, Proposition 2.4.2 and Corollary 2.4.3, §2.4, pp. 46–47).

## Sources

- Jiří Lebl, *Guide to Cultivating Complex Analysis*, v1.10, Definitions 1.1.3 and 2.1.1 (pp. 11, 27); Theorem 3.3.3 (p. 74) for complex derivatives of all orders. Propositions 7.1.3–7.1.4 and the observation on the real and imaginary parts (p. 167) give smoothness in the real coordinates. Theorem 3.3.4 (pp. 74–75) gives the integral formulas, and Proposition 2.1.4 (p. 28) gives the coordinate identities.
- Matthias Beck, Gerald Marchesi, Dennis Pixton and Lucas Sabalka, *A First Course in Complex Analysis*, edition 1.6 (August 2025), Corollary 5.1.6 and preceding paragraph (§5.1, p. 83); Definitions 1.4.8 (§1.4, p. 13) and 2.2.1 (§2.2, p. 26); Theorems 5.1.1 (p. 81) and 2.3.1(a) (p. 29).

## Related topics

- [Holomorphic functions of several variables are smooth](../../several-complex-variables/regularity-of-holomorphic-functions-of-several-v/cont-diff-on-infty-of-differentiable-on.md)
