# Recovering a thermal tree from leaf transfer data

Consider a finite tree with at least one edge, all its leaves individually labeled, and every nonleaf of degree at least three. Each edge $e$ is a rod of unknown length $\ell_e>0$ and constant cross-section $s_e>0$. Use units in which material conductivity and volumetric heat capacity are both one: axial conductance times length and heat capacity per unit length are both $s_e$, and $u_t=u_{xx}$ in edge arclength. At each interior vertex impose **continuity of temperature and zero-storage Kirchhoff balance**: the heat currents directed from the vertex into its incident rods sum to zero. There is no contact resistance.

For $k>0$ prescribe leaf currents $e^{k^2t}f_i$ directed into the tree. In a separated response $u=e^{k^2t}U$, an edge satisfies $-U''+k^2U=0$. Let $M(k)$ send the vector $f$ to the leaf temperatures $U(i)$. Thus $M_{ij}$ is the reading at $i$ for unit injection at $j$ and zero injection at all other leaves, not a measurement with their temperatures clamped. For $i\ne j$ observe the dimensionless transfer

$$R_{ij}(k)=\frac{M_{ij}(k)}{\sqrt{M_{ii}(k)M_{jj}(k)}}.$$

Two numbers per pair suffice. From observations along **any known sequence** $k\to+\infty$ take

$$d_{ij}=-\lim\frac{\log R_{ij}(k)}{k},\qquad c_{ij}=\lim e^{k d_{ij}}R_{ij}(k).$$

The $d_{ij}$ recover the reduced tree, fixing every leaf label, and all its metric lengths. The $c_{ij}$ then recover *every cross-section ratio*. Specifically, write $S_v=\sum_{e\ni v}s_e$, let $P(i,j)$ be the unique edge path, and let $h_{ij}$ be its number of edges. Then

$$d_{ij}=\sum_{e\in P(i,j)}\ell_e,\qquad 2^{-h_{ij}}c_{ij}=\prod_{e=vw\in P(i,j)} x_e,\qquad x_e=\frac{s_e}{\sqrt{S_v S_w}}.$$

No bound on the degrees other than finiteness is needed. A common rescaling of all cross-sections is invisible to the normalized curves even at finite $k$. One absolute diagonal limit $\lim k M_{ii}(k)=1/s_{e_i}$, for the edge $e_i$ incident to **any one** leaf, fixes that scale.

**Range test for leading data.** Set $d_{ii}=0$. Require symmetry, $d_{ij}>0$ and $c_{ij}>0$ for $i\ne j$. Reconstruct from $d$ a tree with exactly the specified leaves, positive lengths and no degree-two vertices, and verify its path lengths against all pairs. Reject if this fails. On that tree solve the additive path-sum equations for the values $-\log(2^{-h_{ij}}c_{ij})$ edge by edge, and verify *all* these path sums. Write the edge answers as $-\log x_e$. Form the symmetric vertex matrix $X$ with entries $x_e$ on edges and zero elsewhere. The final test is that $Xq=q$ admit a vector with every coordinate strictly positive. These tests are necessary and sufficient for realization of the two arrays of limits; they do not test an arbitrary proposed response curve at finite $k$.

## Depends on

- [Tree metric](../../../../GraphTheory/graph-families-and-operations/tree-metrics-and-the-four-point-condition/is-tree-metric.md)

## Proof depends on

- [Oriented integral balance law](has-deriv-at-integral-of-local-conservat.md)
- [Neumann series under a spectral radius below one](../../../../LinearAlgebra/special-matrices/nonnegative-matrices-and-perron-frobenius-theory/m-matrices-and-inverse-positive-matrices/m-matrices-and-hurwitz-stability/has-sum-pow-of-spectral-radius-lt-one.md)
- [Split decomposition of a tree metric and uniqueness of lengths](../../../../Biology/phylogenetics/distance-methods/neighbor-joining/tree-metric-reconstruction/buneman-reconstruction.md)

## Expansion

A good expansion links pages for:

- The large-frequency transfer asymptotics as a sum over walks between leaves.
- Reconstruction of the reduced tree and its edge lengths from distances between leaves.
- Recovery of relative edge cross-sections from the leading amplitudes via edge factors and a positive fixed vector.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=28), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §1.4.2, Example 1.4.5, (1.4.10)–(1.4.12), printed pp. 18–19, for the conductive flux, heat capacity and constant-coefficient rod equation. The junction hypotheses are part of the model. The main result is derived here.
