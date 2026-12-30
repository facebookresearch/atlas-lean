# Chain rule in holomorphic coordinates

Let $n,m\ge 1$ be integers, $U\subseteq\mathbb C^n$ and $V\subseteq\mathbb C^m$ open. Suppose $h=(h_1,\ldots,h_m):U\to V$ and $H:V\to\mathbb C$ are holomorphic, that is, complex Fréchet differentiable throughout their domains. Then $H\circ h$ is holomorphic on $U$. At every $p\in U$, for each $1\le r\le n$,

$$
\partial_r(H\circ h)(p)=\sum_{k=1}^m \partial_k H(h(p))\,\partial_r h_k(p).
$$

Each $\partial_i$ is the one-variable complex derivative with the other coordinates held fixed. For $n=1$ the inner map is a holomorphic curve and $\partial_1$ on $U$ denotes ordinary complex differentiation.

## Depends on

- [Topological space](../../../../Topology/topological-spaces/topological-space.md): open sets.
- [Fréchet differentiability at a point](../../../calculus-in-normed-spaces/frechet-derivatives/fr-chet-differentiability/differentiability-at-a-point.md)
- [Complex derivative at a point](../../cauchy-theory/cauchy-riemann-equations/complex-derivative.md)

## Proof depends on

- [Fréchet derivative of a composition](../../../calculus-in-normed-spaces/frechet-derivatives/fr-chet-differentiability/composition.md)
- [The Wirtinger chain rule through several complex coordinates](../wirtinger-derivatives-and-the-cauchy-green-trans/wirtinger-chain-rule-through-several-complex-coordinates.md)
- [Holomorphy and the coordinate Cauchy–Riemann equations on an open set](holomorphy-and-the-coordinate-cauchy-riemann-equations-on-an-open-set.md)
- [Iterated derivatives on a complex line](../holomorphic-functions-of-several-variables-are-a/iterated-deriv-comp-line.md): order one along a coordinate axis.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=29), v4.5 (December 9, 2026), §1.3, Definition 1.3.4, Theorem 1.3.5 and the scalar chain rule immediately after its proof, pp. 29–30; §1.1, p. 15, for the coordinate derivative.
