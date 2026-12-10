# A primitive constructed from vanishing closed-path integrals

Fix $z_0$ in an open connected set $G\subseteq\mathbb C$. Let $f:G\to\mathbb C$ be continuous and assume that its integral around every closed piecewise smooth path in $G$ is zero. For $z\in G$, choose any piecewise smooth path $\eta$ in $G$ from $z_0$ to $z$. The value

$$
F(z)=\int_\eta f(w)\,dw
$$

is independent of this choice, and $F$ is a primitive of $f$ on $G$.

## Depends on

- [Topological space](../../../../Topology/topological-spaces/topological-space.md)
- [Connected space](../../../../Topology/general-topology/connectedness/connected-space.md)
- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md)
- [Piecewise smooth path in the complex plane](piecewise-smooth-plane-path.md)
- [Complex integral along a piecewise smooth path](integral-on-a-piecewise-smooth-plane-path.md)
- [Primitive of a function on a plane region](primitive-on-a-plane-region.md)

## Proof depends on

- [Fundamental theorem of contour integration](contour-integral-of-has-deriv-at.md): the endpoint formula for integrating the constant function $1$.
- [ML estimate for contour integrals](norm-contour-integral-le.md): the estimate on that segment, parametrized at constant speed.
- [The reverse of a piecewise smooth path is piecewise smooth](../winding-numbers-of-closed-piecewise-c1-paths/symm.md)
- [Trans](../winding-numbers-of-closed-piecewise-c1-paths/trans.md)
- [Is Piecewise C1 segment](../winding-numbers-of-closed-piecewise-c1-paths/is-piecewise-c1-segment.md)

## Expansion

Attach the existence of horizontal-and-vertical segment chains in a plane region (Beck et al., Theorem 1.4.16) and the linearity, reversal and concatenation formulas for path integrals (Proposition 4.1.8(a)–(c)).

## Sources

- Matthias Beck, Gerald Marchesi, Dennis Pixton and Lucas Sabalka, [*A First Course in Complex Analysis*](https://matthbeck.github.io/papers/complex.pdf), ed. 1.6 (August 2025), §4.2, Theorem 4.2.9 and proof, pp. 66–67; §1.4, Theorem 1.4.16, p. 15; §4.1, Proposition 4.1.8, pp. 63–64.
