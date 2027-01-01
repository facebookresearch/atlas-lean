# Holomorphy of complex coordinate derivatives

Let $m\ge 1$ be an integer and $V\subseteq\mathbb C^m$ open. If $H:V\to\mathbb C$ is holomorphic, then for every $1\le k\le m$ its complex partial derivative $\partial_k H$ is holomorphic on $V$. Here holomorphy means complex Fréchet differentiability throughout the open set. With $e_k$ the vector having a single $1$ in position $k$ and zeros elsewhere, the derivative in question is

$$
\partial_k H(p)=\left.\frac{d}{dt}H(p+t e_k)\right|_{t=0},\qquad p\in V,\quad t\in\mathbb C.
$$

## Depends on

- [Topological space](../../../../Topology/topological-spaces/topological-space.md): open sets.
- [Fréchet differentiability at a point](../../../calculus-in-normed-spaces/frechet-derivatives/fr-chet-differentiability/differentiability-at-a-point.md)
- [Complex derivative at a point](../../cauchy-theory/cauchy-riemann-equations/complex-derivative.md)

## Proof depends on

- [Holomorphic functions of several variables are smooth](cont-diff-on-infty-of-differentiable-on.md)
- [The derivative criterion for one more order on an open set](../../../calculus-in-normed-spaces/smooth-maps/derivative-criterion-on-an-open-set.md)
- [Iterated derivatives on a complex line](../holomorphic-functions-of-several-variables-are-a/iterated-deriv-comp-line.md): order one.
- [Fréchet derivative of a composition](../../../calculus-in-normed-spaces/frechet-derivatives/fr-chet-differentiability/composition.md): evaluation at $e_k$.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=15), v4.5 (December 9, 2026), §1.1, Proposition 1.1.3, second assertion, and the coordinate limit immediately preceding it, p. 15.
