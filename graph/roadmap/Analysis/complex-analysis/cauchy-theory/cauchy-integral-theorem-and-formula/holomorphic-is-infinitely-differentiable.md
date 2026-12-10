# Holomorphic functions are infinitely differentiable

Let $G \subseteq \mathbb{C}$ be a region (a connected open set) and let $f : G \to \mathbb{C}$ be complex-differentiable at every point of $G$: at each $z_0 \in G$ the difference quotient $(f(z) - f(z_0))/(z - z_0)$ has a limit $f'(z_0)$ as $z \to z_0$. Then:

1. $f$ is infinitely differentiable in $G$: the complex derivatives $f', f'', f''', \dots$, and so $f^{(n)}$ for every $n \ge 1$, exist at every point of $G$;
2. writing $z = x + iy$ and regarding $f$ as a function of the two real variables $x, y$, all partial derivatives of $f$ of every order with respect to $x$ and $y$ exist and are continuous on $G$.

## Depends on

- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Connected space](../../../../Topology/general-topology/connectedness/connected-space.md): connectedness of the subspace $G$.
- [Topological space](../../../../Topology/topological-spaces/topological-space.md): open sets.
- [Partial derivative along a coordinate axis](../../../real-functions/multivariable-calculus/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv.md): coordinate differentiation of the real components where the derivatives exist.

## Expansion

Attach Beck et al.'s Cauchy integral formula for the first two derivatives (Theorem 5.1.1, p. 81) and the coordinate Cauchy–Riemann identities (Theorem 2.3.1(a), p. 29).

## Sources

- Matthias Beck, Gerald Marchesi, Dennis Pixton and Lucas Sabalka, *A First Course in Complex Analysis*, edition 1.6 (August 2025), open textbook, <https://matthbeck.github.io/papers/complex.pdf>: Corollary 5.1.6, §5.1, p. 83; the paragraph just before it on p. 83 says that the partial derivatives meant are those obtained by any finite sequence of partial differentiations. Regions are Definition 1.4.8, §1.4, p. 13, and the derivative is Definition 2.2.1, §2.2, p. 26.

## Related topics

- [Holomorphic functions of several variables are smooth](../../several-complex-variables/regularity-of-holomorphic-functions-of-several-v/cont-diff-on-infty-of-differentiable-on.md)
