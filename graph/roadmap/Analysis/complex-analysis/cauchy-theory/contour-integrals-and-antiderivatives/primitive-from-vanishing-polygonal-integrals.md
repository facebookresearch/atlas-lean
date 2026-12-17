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
- [ML estimate for contour integrals](norm-contour-integral-le.md): the estimate on the short segment from $z$ to $z+h$.

## Expansion

- Prove that any two points of an open connected set $G\subseteq\mathbb C$ are joined by a finite chain of horizontal and vertical segments lying in $G$ (stated without proof in Beck et al., 2025, §1.4, Theorem 1.4.16, p. 15).
- Prove that each $z\in G$ is joined to $z_0$ by a chain of horizontal and vertical segments $z_0,z_1,\dots,z_n=z$ in $G$ with $n\ge1$ and $z_k\ne z_{k+1}$ for every $k$ (not covered in Beck et al., 2025, §1.4, Theorem 1.4.16, p. 15).
- Prove that a chain of segments $z_0,\dots,z_n$ with $n\ge1$ and $z_k\ne z_{k+1}$ for every $k$ parametrizes as a piecewise smooth path from $z_0$ to $z_n$ (not covered in Beck et al., 2025, §1.4, paragraph after Theorem 1.4.16, p. 15).
- Prove that for a piecewise smooth path $\gamma$, functions $f,g$ continuous on $\gamma$ and $c\in\mathbb C$, $\int_\gamma(f+cg)=\int_\gamma f+c\int_\gamma g$ (Beck et al., 2025, §4.1, Proposition 4.1.8(a) and its proof, p. 63).
- Prove that the reverse $-\gamma(t)=\gamma(a+b-t)$ of a piecewise smooth path $\gamma$ on $[a,b]$ is piecewise smooth (used without proof in Beck et al., 2025, §4.1, Proposition 4.1.8(b) and its proof, p. 63).
- Prove that if $\gamma_2$ starts where $\gamma_1$ ends, the path $\gamma_1\gamma_2$ following $\gamma_1$ and then $\gamma_2$ is piecewise smooth (used without proof in Beck et al., 2025, §4.1, Proposition 4.1.8(c) and its proof, pp. 63–64).
- Prove that $\int_{-\gamma}f=-\int_\gamma f$ (Beck et al., 2025, §4.1, Proposition 4.1.8(b) and its proof, p. 63).
- Prove that $\int_{\gamma_1\gamma_2}f=\int_{\gamma_1}f+\int_{\gamma_2}f$ (Beck et al., 2025, §4.1, Proposition 4.1.8(c) and its proof, pp. 63–64).
- Prove that reversing a polygonal path, or following one polygonal path by another that starts where it ends, gives a polygonal path (not covered in Beck et al., 2025, §4.2, Corollary 4.2.10, p. 67).
- Prove that for polygonal paths $\sigma_1,\sigma_2$ in $G$ from $z_0$ to $z$, the path $\sigma_1(-\sigma_2)$ is a closed polygonal path in $G$ whose integral of $f$ is $\int_{\sigma_1}f-\int_{\sigma_2}f$ (stated without proof in Beck et al., 2025, §4.2, Corollary 4.2.10, p. 67, following the proof of Theorem 4.2.9, pp. 66–67).
- Prove that $F(z+h)-F(z)=\int_\gamma f$ for every polygonal path $\gamma$ in $G$ from $z$ to $z+h$ (stated without proof in Beck et al., 2025, §4.2, Corollary 4.2.10, p. 67, following the proof of Theorem 4.2.9, pp. 66–67).
- Prove that $\int_\gamma 1\,dw=h$ for every piecewise smooth path $\gamma$ from $z$ to $z+h$ (Beck et al., 2025, §4.2, Theorem 4.2.5, used in the proof of Theorem 4.2.9, p. 66).
- Prove that if $|h|$ is small enough then the segment $\lambda$ from $z$ to $z+h$ lies in $G$ (stated without proof in Beck et al., 2025, §4.2, proof of Theorem 4.2.9, p. 66).
- Prove that for such $h\ne0$, $\frac{F(z+h)-F(z)}{h}-f(z)=\frac1h\int_\lambda\bigl(f(w)-f(z)\bigr)\,dw$ (stated without proof in Beck et al., 2025, §4.2, Corollary 4.2.10, p. 67, following the proof of Theorem 4.2.9, equation (4.2), p. 66).
- Prove that $\bigl|\frac1h\int_\lambda(f(w)-f(z))\,dw\bigr|\le\max_{w\in\lambda}|f(w)-f(z)|$ (Beck et al., 2025, §4.1, Proposition 4.1.8(d), applied in the proof of Theorem 4.2.9, p. 67).
- Prove that $\max_{w\in\lambda}|f(w)-f(z)|\to0$ as $h\to0$ (Beck et al., 2025, §4.2, proof of Theorem 4.2.9, pp. 66–67).

For linearity, reversal and concatenation, use Romik, §5, Proposition 1(a)–(b), p. 15. For segment chains, Lebl, §3.1.4, Definition 3.1.12 and Exercise 3.1.14, p. 60, treats arbitrary directions; the horizontal-and-vertical chain existence theorem for a plane region still needs a source.

## Related topics

- [A primitive constructed from vanishing closed-path integrals](primitive-from-vanishing-closed-path-integrals.md)
- [Cauchy–Goursat theorem for rectangles](../contour-integrals-over-rectangles/boundary-integral-eq-zero.md): vanishing on the boundary of a rectangle under a differentiability hypothesis.

## Sources

- Matthias Beck, Gerald Marchesi, Dennis Pixton and Lucas Sabalka, *A First Course in Complex Analysis*, edition 1.6 (August 2025), §4.2, Corollary 4.2.10 and Theorem 4.2.9, pp. 66–67, equation (4.2); §1.4, Theorem 1.4.16, p. 15; §4.1, Proposition 4.1.8, including (a)–(c), pp. 63–64.
- Jiří Lebl, *Guide to Cultivating Complex Analysis*, version 1.10, §3.1.4, Definition 3.1.12 and Exercise 3.1.14, p. 60 (polygonal chains and same-endpoint approximation of a path integral by polygonal integrals; no restriction to horizontal and vertical segments).
- Dan Romik, *Complex Analysis Lecture Notes*, May 14, 2020, §5, Proposition 1(a)–(c), p. 15 (integral rules), and Proposition 2 and its proof, p. 16 (the base-point construction and short-segment estimate under vanishing on all closed contours).
