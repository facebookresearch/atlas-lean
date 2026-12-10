# A primitive constructed from integrals over polygonal paths

Let $G\subseteq\mathbb C$ be open and connected, fix $z_0\in G$, and let $f:G\to\mathbb C$ be continuous. Suppose $\int_\lambda f(w)\,dw=0$ whenever $\lambda$ is a closed polygonal path in $G$, that is, a finite chain of directed line segments ending where it started. Then integrating from $z_0$ defines a primitive of $f$ on $G$: for each $z\in G$,

$$
F(z)=\int_\eta f(w)\,dw
$$

has the same value for every polygonal path $\eta$ in $G$ from $z_0$ to $z$.

## Depends on

- [Topological space](../../../../Topology/topological-spaces/topological-space.md)
- [Connected space](../../../../Topology/general-topology/connectedness/connected-space.md)
- [Subspace topology](../../../../Topology/topological-spaces/lattice-of-topologies-and-induced-topologies/subspace-topology.md)
- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md)
- [Polygonal Line](../../../../Combinatorics/not-yet-classified/polygonal-drawing/polygonal-line.md): the ordered chain of straight segments, identifying the complex plane with the real plane.
- [Complex integral along a piecewise smooth path](integral-on-a-piecewise-smooth-plane-path.md)
- [Primitive of a function on a plane region](primitive-on-a-plane-region.md)

## Proof depends on

- [Fundamental theorem of contour integration](contour-integral-of-has-deriv-at.md): the endpoint formula for integrating the constant function $1$.
- [ML estimate for contour integrals](norm-contour-integral-le.md): the estimate on the short segment from $z$ to $z+h$, as in (4.2).

## Expansion

Attach the existence of horizontal-and-vertical segment chains in a plane region (Beck et al., Theorem 1.4.16) and the linearity, reversal and concatenation formulas for path integrals (Proposition 4.1.8(a)–(c)).

## Related topics

- [A primitive constructed from vanishing closed-path integrals](primitive-from-vanishing-closed-path-integrals.md)
- [Cauchy–Goursat theorem for rectangles](../contour-integrals-over-rectangles/boundary-integral-eq-zero.md): vanishing on the boundary of a rectangle under a differentiability hypothesis.

## Sources

- Matthias Beck, Gerald Marchesi, Dennis Pixton and Lucas Sabalka, [*A First Course in Complex Analysis*](https://matthbeck.github.io/papers/complex.pdf), ed. 1.6 (August 2025), §4.2, Corollary 4.2.10 and its proof reference to Theorem 4.2.9, pp. 66–67; §1.4, Theorem 1.4.16, p. 15; §4.1, Proposition 4.1.8, pp. 63–64.
