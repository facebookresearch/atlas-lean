# A primitive constructed from vanishing closed-path integrals

Fix $z_0$ in an open connected set $G\subseteq\mathbb C$. Let $f:G\to\mathbb C$ be continuous and assume that its integral around every closed piecewise smooth path in $G$ is zero. For $z\in G$, choose any piecewise smooth path $\eta$ in $G$ from $z_0$ to $z$. The value

$$
F(z)=\int_\eta f(w)\,dw
$$

is independent of this choice, and $F$ is a primitive of $f$ on $G$.

## Depends on

- [Topological space](../../../../../Topology/topological-spaces/topological-space.md)
- [Connected space](../../../../../Topology/general-topology/connectedness/connected-space.md)
- [Subspace topology](../../../../../Topology/topological-spaces/lattice-of-topologies-and-induced-topologies/subspace-topology.md)
- [Continuous map between topological spaces](../../../../../Topology/topological-spaces/continuous-map.md)
- [Piecewise smooth path in the complex plane](piecewise-smooth-plane-path.md)
- [Complex integral along a piecewise smooth path](integral-on-a-piecewise-smooth-plane-path.md)
- [Primitive of a function on a plane region](primitive-on-a-plane-region.md)

## Proof depends on

- [Fundamental theorem of contour integration](contour-integral-of-has-deriv-at.md): the endpoint formula for integrating the constant function $1$.
- [ML estimate for contour integrals](norm-contour-integral-le.md): the estimate on the short segment from $z$ to $z+h$.
- [Reverse of a path](../../../../../Topology/algebraic-topology/homotopy-theory/paths-and-path-homotopies/inverse-path.md): the underlying reversal before joining two paths.

## Expansion

Attach the segment-chain existence theorem for plane regions and the linearity, reversal and concatenation rules for piecewise smooth paths, including the admissibility of the reversed and joined paths.

## Sources

- Matthias Beck, Gerald Marchesi, Dennis Pixton and Lucas Sabalka, *A First Course in Complex Analysis*, edition 1.6 (August 2025), §4.2, Theorem 4.2.9 and proof, pp. 66–67, equation (4.2); §1.4, Theorem 1.4.16, p. 15; §4.1, Proposition 4.1.8, including (a)–(c), pp. 63–64.
- Dan Romik, *Complex Analysis Lecture Notes*, May 14, 2020, §5, Proposition 1(a)–(c), p. 15, and Proposition 2 and its proof, p. 16 (linearity, joining and reversal, path independence from closed-path vanishing, and the derivative estimate on a short segment).
- Jiří Lebl, *Basic Analysis II*, version 6.3, §9.3, p. 83 and Exercise 9.3.8(a), p. 89 (piecewise smooth paths between points of a connected open set).
- Jiří Lebl, *Guide to Cultivating Complex Analysis*, version 1.10, §3.1.4, Exercise 3.1.11, p. 59 (joining at a common endpoint), Definition 3.1.12 and Exercise 3.1.14, p. 60 (a polygonal replacement with the same endpoints).
