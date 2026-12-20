# Constant finite valence gives a holomorphic covering map

Let $U,V\subseteq\mathbb C$ be open, and let $f:U\to V$ be holomorphic and onto. Suppose there is a fixed positive integer $k$ such that each $w\in V$ has exactly $k$ distinct preimages under $f$. These are points of $U$, not zeros counted with multiplicity.

Then $f'$ is nowhere zero on $U$, and $f$ is a holomorphic covering map. More explicitly, each $w\in V$ has an open disc $D\subseteq V$ about it for which the whole set $f^{-1}(D)$ is the union of $k$ pairwise disjoint connected open sets. The restriction of $f$ to each of these sets is a biholomorphism onto $D$.

## Depends on

- [Open ball in a pseudometric space](../../../../../Topology/metric-spaces/metric-open-ball.md): a target disc about the chosen value.
- [Connected space](../../../../../Topology/general-topology/connectedness/connected-space.md): each open sheet is connected.
- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): complex differentiation of the map on its open source.
- [Biholomorphic maps between open sets of the plane](../../../geometric-function-theory/riemann-mapping-theorem/is-biholomorphic-on.md): both the sheet map and its inverse are holomorphic.

## Proof depends on

- [Analytic On Nhd iff differentiable On of finite Dimensional](../../../several-complex-variables/holomorphic-functions-of-several-variables-are-a/analytic-on-nhd-iff-differentiable-on-of.md): on the open source the map is analytic.
- [Local normal form, nonconstant case](exists-eq-add-pow.md): no fiber contains an open set. At each of the $k$ preimages of $w$, use a disjoint coordinate neighborhood in which $f=w+u^{m_j}$, with $m_j\ge1$.
- [Multiplication in polar form](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/the-principal-logarithm-of-a-product/multiplication-in-polar-form.md): for $t>0$ the $m_j$ distinct points $t^{1/m_j}\exp(2\pi i\ell/m_j)$, $0\le\ell<m_j$, all have $m_j$-th power $t$.
- [An injective holomorphic map is biholomorphic onto its image](../../../geometric-function-theory/injective-holomorphic-maps/is-biholomorphic-on-image-of-inj-on.md): each coordinate has open image about zero and a holomorphic inverse. For sufficiently small $t>0$ all the listed roots are in the respective images, giving at least $\sum_j m_j$ preimages of $w+t$. Thus every $m_j=1$. Restrict the $k$ inverses to a common disc; at every value their $k$ distinct points exhaust the fiber.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis*](https://www.jirka.org/ca/ca.pdf#page=226), v1.10 (November 5, 2026), §10.2.2, Definition 10.2.7 and Example 10.2.10, printed p. 226. The example states both conclusions; their proofs are posed as exercises in Exercise 5.6.4 (p. 147) and Exercise 10.2.10 (p. 227).
- Pinned Mathlib: [polynomial evaluation is a topological covering away from critical values](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/CoveringMap.lean#L58-L67).
