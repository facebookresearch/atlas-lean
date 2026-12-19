# A holomorphically convex proper domain is a domain of holomorphy

Let $U\subsetneq\mathbb C^n$ be a domain in which the relative holomorphic hull of every relatively compact subset is relatively compact in $U$. Then $U$ is a domain of holomorphy: there are no nonempty open sets $V,W$ with $V\subseteq U\cap W$, $W$ connected and not contained in $U$, for which every holomorphic function on $U$ agrees on $V$ with a holomorphic function on $W$.

## Depends on

- [Holomorphic hull relative to a domain](relative-holomorphic-hull.md)
- [Pseudoconvex domains](../is-pseudoconvex-domain.md)
- [Domain of holomorphy in complex coordinate space](../complete-reinhardt-domains/domain-of-holomorphy.md)
- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Connected space](../../../../../Topology/general-topology/connectedness/connected-space.md)
- [Compact space](../../../../../Topology/topological-spaces/compact-space.md)

## Proof depends on

- [A separating series along a hull-fixed compact exhaustion](../../locally-uniform-limits-of-holomorphic-functions/a-separating-series-along-a-hull-fixed-compact-exhaustion.md): along a hull-fixed exhaustion and points tending to a boundary point, it gives a holomorphic function on $U$ whose modulus tends to infinity along those points.
- [Ends of locally compact spaces](../../../../../Topology/compactness/ends-of-locally-compact-spaces.md): use only the compact-exhaustion statement, with interiors covering the domain so every compact subset lies in one stage.
- [Identity theorem for holomorphic maps](../../../../../Geometry/differential-geometry/differentiable-manifolds/complex-geometry/identity-and-open-mapping-theorems-for-holomorph/holomorphic-identity-on-connected-comple.md): For the common-extension definition, fix a component of $U\cap W$ meeting $V$ and apply identity there. In using the boundary blow-up construction, choose the approaching sequence inside that component.

## Expansion

Attach the choice of a compact exhaustion of $U$ by sets equal to their hulls relative to $U$, and of points $p_\ell\in K_\ell\setminus K_{\ell-1}$ converging to the chosen boundary point (Theorem 2.6.3, proof of (iii) ⇒ (i), p. 101). Spell out the component selection: follow a path in $W$ from $V$ to its first exit from $U$ and take points on the path before that exit.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf), v4.5 (December 9, 2026), §2.6, Theorem 2.6.3(iii) ⇒ (i), pp. 100–101, and Definition 2.6.1, p. 98. The construction of each separating function is posed as an exercise in Exercise 2.6.14, p. 102. Choosing the approach within the component where agreement is known makes explicit the last step for Definition 2.1.1, p. 47.
