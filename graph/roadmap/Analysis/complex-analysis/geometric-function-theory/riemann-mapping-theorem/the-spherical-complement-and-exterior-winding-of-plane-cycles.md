# Connectedness of the spherical complement and exterior winding of plane cycles

Let $U\subseteq\mathbb C$ be a nonempty connected open set, and let $S=\mathbb C_\infty\setminus U$ in the Riemann sphere $\mathbb C_\infty=\mathbb C\cup\{\infty\}$. Then $S$ is connected if and only if every cycle $\Gamma$ in $U$ has winding number zero at every $a\in\mathbb C\setminus U$.

Here one can test finite integer sums $\Gamma=\sum_j m_j\gamma_j$ of closed piecewise $C^1$ paths in $U$, regular on each piece with one-sided derivatives at its endpoints. The exterior winding number is the signed sum

$$n(\Gamma;a)=\frac{1}{2\pi i}\sum_j m_j\int_{\gamma_j}\frac{d\zeta}{\zeta-a}.$$

It matters that the complement includes infinity: for the punctured plane the finite complement is a singleton but the spherical complement consists of two points. For $U=\mathbb C$, $S=\{\infty\}$ and the finite exterior-point test is vacuous.

## Depends on

- [Chordal distance on the Riemann sphere](../../../../Dynamics/complex-dynamics/fatou-components-of-rational-maps/chordal-dist.md): the topology of $\mathbb C_\infty$ in which $S$ is taken.
- [Subspace topology](../../../../Topology/topological-spaces/lattice-of-topologies-and-induced-topologies/subspace-topology.md): the topology on $S$ inherited from $\mathbb C_\infty$.
- [Connected space](../../../../Topology/general-topology/connectedness/connected-space.md): use the subspace topology inherited from the sphere; no path-connectedness assumption on the complement is needed.
- [Compact subset](../../../../Topology/compactness/compact-subsets/compact-subset.md): the neighborhoods of infinity contain the complements of compact subsets of the plane, together with infinity.
- [Path in a topological space](../../../../Topology/algebraic-topology/homotopy-theory/paths-and-path-homotopies/path-topological-space.md): the paths in the cycle have equal endpoints and may have different base points.
- [Cauchy-type integral of a continuous density](../../cauchy-theory/winding-numbers-of-closed-piecewise-c1-paths/cauchy-type-integral-of-a-continuous-density.md): density one gives the reciprocal-kernel integral along each path; add these using the integer coefficients.

## Proof depends on

- [First derivative of a Cauchy-type integral](../../cauchy-theory/winding-numbers-of-closed-piecewise-c1-paths/first-derivative-of-a-cauchy-type-integral.md): off a closed path, differentiating its index with respect to $a$ gives the normalized path integral of $(\zeta-a)^{-2}$.
- [Fundamental theorem of contour integration](../../cauchy-theory/contour-integrals-and-antiderivatives/contour-integral-of-has-deriv-at.md): the kernel just obtained has primitive $-(\zeta-a)^{-1}$ in $\zeta$. Summing its endpoint differences around the closed path gives zero. Thus the index has zero derivative; applying the same theorem to a segment in a small disc off the trace shows that it is locally constant. So is the finite signed sum.
- [Winding numbers vanish near infinity](../../cauchy-theory/winding-numbers-of-closed-piecewise-c1-paths/eventually-winding-number-eq-zero.md): each path index vanishes near infinity. So $n(\Gamma;\cdot)$, extended by zero at infinity, is locally constant on $S$. If $S$ is connected, the value must be the one it takes at infinity, namely zero.
- [Compactness by finite subcovers](../../../../Topology/compactness/compact-subsets/finite-subcover.md): conversely, write a disconnected $S$ as a union of disjoint nonempty closed sets $K,T$ with $\infty\in T$. Then $K$ is compact in the plane. Fix $a\in K$. Cover $K$ by finitely many open discs whose doubled discs still miss $T$. Choose a square grid of diagonal smaller than the least of the chosen radii, translated so that $a$ is not on a grid line. Select all closed squares meeting $K$. Finitely many do, since $K$ is bounded, and every selected square misses $T$.
- [Boundary integral over a rectangle](../../cauchy-theory/contour-integrals-over-rectangles/boundary-integral.md): add the counterclockwise boundaries of the selected squares and cancel common edges with opposite orientations. Every surviving edge, including its endpoints, avoids $K$: if it met $K$, both adjacent squares would have been selected. Thus the remaining edges lie in $U$. Each vertex has equal numbers of incoming and outgoing edges. Following edges until a vertex repeats and successively removing the resulting directed circuits decomposes the remaining edges into closed polygonal paths in $U$. Their sum has the same integral at $a$ as the original square boundaries.
- [Rectangle integral of the Cauchy kernel at an interior point](../../cauchy-theory/contour-integrals-over-rectangles/boundary-integral-of-bounds-inv-sub-eq-t-2.md): the point $a$ lies strictly inside exactly one grid square, which is selected. That square contributes $2\pi i$ to the integral of $(\zeta-a)^{-1}$.
- [Cauchy kernel with the pole outside a rectangle](../../cauchy-theory/contour-integrals-over-rectangles/boundary-integral-inv-sub-eq-zero-of-not.md): all other selected squares have $a$ outside their closed carriers and contribute zero. The resulting cycle in $U$ therefore has exterior winding number one at $a$, contradicting the vanishing test.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf#page=163), v1.10 (November 5, 2026), §6.3, Theorem 6.3.8, printed p. 163, in the exterior-index formulation of Definition 4.3.1, p. 99. For the forward direction and punctured-plane example see [Proposition 4.3.7, pp. 102–103](https://www.jirka.org/ca/ca.pdf#page=102). In the reverse direction Lebl invokes [Lemma 6.3.7, p. 160](https://www.jirka.org/ca/ca.pdf#page=160); its footnote describes the square-grid alternative. Only a cycle detecting one point of the separated compact set is needed here.
