# Recovering polygon vertices from analytic area moments

Let $P\subset\mathbb C$ be a closed convex polygon of positive area, with ordinary area measure $dA$ of density one. Only its genuine corners count as vertices; subdivisions of a straight edge are not data. Assume the number $N$ of vertices obeys $3\le N\le M$, with $M$ known. Then the complex analytic area moments

$$m_k=\int_P z^k\,dA(z),\qquad 0\le k\le 2M-3,$$

determine $N$ and the unordered vertices in the given complex coordinates, hence the entire polygon. Mixed moments involving $\bar z$ are not required. An explicit construction uses $s_0=s_1=0$ and $s_l=l(l-1)m_{l-2}$ for $2\le l\le 2M-1$: $N$ is the rank of $(s_{i+j})_{0\le i,j<M}$ over $\mathbb C$, and a single linear system with the leading $N\times N$ submatrix gives a monic polynomial whose roots are precisely the vertices.

For the counterclockwise vertex list $v_1,\ldots,v_N$ (cyclic indices) set $d_j=v_{j+1}-v_j$, $\tau_j=\bar d_j/d_j$ and $w_j=(\tau_j-\tau_{j-1})/(2i)$. The associated exterior Cauchy transform $C_P(\zeta)=\int_P(\zeta-z)^{-1}\,dA(z)$ satisfies, on the unbounded component outside $P$,

$$C_P''(\zeta)=\sum_{j=1}^N\frac{w_j}{\zeta-v_j}.$$

Every weight is nonzero, even if the corresponding vertex is zero. They are in general complex; the Hankel rank test does not use positivity of this discrete representation.

There is a quantitative local stability bound at fixed $N$. Let $P,Q$ both have $N$ genuine vertices in $|z|\le R$, with vertex separations within each polygon at least $\delta>0$. Suppose $|w_j(P)|\ge\omega>0$, and put

$$\epsilon=\max_{0\le l\le 2N-1}|s_l(P)-s_l(Q)|,\qquad D=\frac{(1+R)^{2N-1}}{\omega\delta^{N-1}}\epsilon.$$

If $D<(\delta/2)^N$, their vertices can be matched bijectively with every displacement at most $D(2/\delta)^{N-1}$. The same bound holds for the Hausdorff distance of the filled sets. In terms of raw moment error one may use $(2N-1)(2N-2)\max_{k\le2N-3}|m_k(P)-m_k(Q)|$ in place of $\epsilon$, with the corresponding smallness condition. This is stability between admissible polygons, not stability of rank detection at a degenerating corner. Rotations of regular $N$-gons show that data only through order $N-1$ cannot identify every such polygon; no optimality claim is made for $2M-3$.

## Depends on

- [Convex polygons](../../../../Geometry/convex-geometry/combinatorial-convexity/fair-partitions-of-convex-polygons/is-convex-polygon.md)
- [Finite Hankel matrix](../../../../LinearAlgebra/special-matrices/hankel-matrices/hankel-fin.md)

## Proof depends on

- [Green's theorem](../../../real-functions/multivariable-calculus/integration-in-several-variables/greens-theorem.md)
- [Laurent expansion on an annulus](../../../complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/laurent-expansion.md)
- [Evaluated Lagrange basis polynomial](../../../approximation-theory/polynomial-approximation-and-interpolation/lagrange-interpolation/eval-basis.md)
- [The convex hull of a finite set is compact](../../../convex-analysis-and-variations/convex-sets-hulls-and-combinations/convex-hulls-of-finite-sets/convex-hull-of-finite-set-is-compact.md)

## Related topics

- [Compactly supported measures are determined by their moments](ext-of-forall-integral-pow-eq-of-compl-i.md): compact real-interval determinacy uses all integer moments; the finite analytic-moment assertion here relies on the planar polygon model.

## Expansion

A good expansion links:

- a page stating that the consecutive edge vectors of a convex polygon, taken counterclockwise through its genuine corners, always turn strictly left;
- a page stating the complex form $\oint_{\partial P}F\,dz=2i\int_P\partial_{\bar z}F\,dA$ of Green's formula (Ivrii, Appendix A.1.1, (A.1.4), printed p. 402, gives the real form);
- a page stating the corner-weight identity $s_l=\sum_jw_jv_j^l$ for $l\ge0$, and that each corner weight is nonzero;
- a page stating that the Hankel matrix of the power sums $\sum_jw_jv_j^{i+j}$ with distinct nodes and nonzero weights factors through a Vandermonde matrix and has rank equal to the number of nodes;
- a page stating the Lagrange-interpolation stability bound for the nodes of such power sums.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=412), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), Appendix A.1.1, (A.1.4), printed p. 402, for the counterclockwise boundary orientation. The main result is derived here.
