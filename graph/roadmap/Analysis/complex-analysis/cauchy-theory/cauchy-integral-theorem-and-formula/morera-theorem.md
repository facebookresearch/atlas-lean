# Morera's theorem

Let $G \subseteq \mathbb{C}$ be a region (a connected open set) and let $f : G \to \mathbb{C}$ be continuous. Suppose that

$$
\int_\gamma f = 0
$$

for every closed piecewise smooth path $\gamma$ whose image lies in $G$. Then $f$ is holomorphic in $G$: at every $z_0 \in G$ the difference quotient $(f(z) - f(z_0))/(z - z_0)$ has a limit as $z \to z_0$.

Here a path is a continuous map $\gamma : [a, b] \to \mathbb{C}$ on a closed bounded interval, and it is closed when $\gamma(a) = \gamma(b)$. It is smooth when its derivative exists at every interior point and extends to a continuous function on all of $[a, b]$ that is nowhere zero, the values at $a$ and $b$ being one-sided limits. It is piecewise smooth when there are points $a = c_0 < c_1 < \dots < c_m = b$ such that $\gamma$ is smooth on each $[c_{j-1}, c_j]$ (the one-sided derivatives at the $c_j$ need not agree), and then

$$
\int_\gamma f = \sum_{j=1}^{m} \int_{c_{j-1}}^{c_j} f(\gamma(t))\,\gamma'(t)\,dt .
$$

## Depends on

- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Connected space](../../../../Topology/general-topology/connectedness/connected-space.md): connectedness of the subspace $G$.
- [Topological space](../../../../Topology/topological-spaces/topological-space.md): open sets.
- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md)
- [Path in a topological space](../../../../Topology/algebraic-topology/homotopy-theory/paths-and-path-homotopies/path-topological-space.md)
- [Fundamental theorem of contour integration](../contour-integrals-and-antiderivatives/contour-integral-of-has-deriv-at.md): the parameter-integral definition on each smooth arc.

## Proof depends on

- [Holomorphic functions are infinitely differentiable](holomorphic-is-infinitely-differentiable.md)

## Expansion

- Prove that every nonempty connected open subset of $\mathbb{C}$ is polygonally path-connected (used without proof in Romik, 2020, Section 5, proof of Proposition 2, p. 16, citing E. M. Stein and R. Shakarchi, *Complex Analysis*, 2003, Chapter 1, exercises). For the empty set, Morera's conclusion is vacuous.
- Use [A primitive constructed from vanishing closed-path integrals](../contour-integrals-and-antiderivatives/primitive-from-vanishing-closed-path-integrals.md): if $f$ is continuous on a nonempty region $\Omega$ and its integral over every closed contour in $\Omega$ vanishes, then $f$ has a primitive on $\Omega$ (Romik, 2020, Section 5, Proposition 2, p. 16).
- Prove that the derivative of a holomorphic function on $\Omega$ is again holomorphic on $\Omega$ (Romik, 2020, Section 7, Theorem 12, p. 22).

## Sources

- Dan Romik, *Complex Analysis Lecture Notes*, May 14, 2020, Theorem 8 (p. 17; proof, p. 23), for Morera with all closed contours; Proposition 2 (p. 16) for the primitive on the region.
- Jiří Lebl, *Guide to Cultivating Complex Analysis*, v1.10, Definitions 1.1.3 and 2.1.1 (pp. 11, 27) for the region and complex derivative; Definitions 3.1.1 and 3.1.3 (pp. 52–53) for closed paths, nonzero one-sided velocities and piecewise integration. Theorems 3.3.3 and 3.3.5 (pp. 74, 76) give holomorphy of the derivative and the local triangle version of Morera.
- Matthias Beck, Gerald Marchesi, Dennis Pixton and Lucas Sabalka, *A First Course in Complex Analysis*, edition 1.6 (August 2025), Corollary 5.2.1 (§5.2, p. 84); Definitions 1.4.11 and 1.4.14 (§1.4, pp. 13–15); Definition 4.1.1 and following paragraph (§4.1, pp. 60–61); Theorem 4.2.9 (§4.2, p. 66).
