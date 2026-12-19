# Sunada Classification of Strongly Isotropic Crystal Nets

Among three-dimensional crystal nets, only the diamond net and the K4 crystal (the srs net) have strongly isotropic standard realizations, in which every permutation of the edges at a vertex is induced by a symmetry of the net.

Let $X$ be a crystal lattice with covering transformation group $L\cong\mathbb{Z}^3$ over a finite connected quotient graph, as in the standard realization theorem, and let $\Phi$ be its standard realization in $\mathbb{R}^3$. For a vertex $x$ let $E_x$ be the set of edges at $x$. The realization $\Phi$ is strongly isotropic if for every two vertices $x,y$ and every bijection $\beta\colon E_x\to E_y$ there is a graph automorphism $g$ of $X$ with $g(x)=y$ and $g|_{E_x}=\beta$, together with a Euclidean motion $\tilde g$ of $\mathbb{R}^3$ satisfying $\Phi\circ g=\tilde g\circ\Phi$.

**Theorem.** The standard realization of a three-dimensional crystal lattice $X$ is strongly isotropic if and only if $X$ is isomorphic to the diamond net (the maximal abelian covering of the graph with two vertices joined by four edges) or to the K4 crystal (the maximal abelian covering of the complete graph $K_4$). The diamond realization has vertex degree 4 with regular tetrahedral stars; the K4 crystal has degree 3 with planar stars at angles $2\pi/3$, and its standard realization is chiral, occurring in two mirror-image forms.

## Context

Sunada singled out the K4 crystal as the mathematical twin of diamond, sharing its maximal symmetry property; the corresponding srs topology appears in chiral frameworks and in the gyroid structures of block copolymers and butterfly wing scales.

## Depends on

- [Kotani-Sunada Standard Realization Theorem for Crystal Nets](kotani-sunada-standard-realization.md)

## Proof depends on

- [Kotani-Sunada Standard Realization Theorem for Crystal Nets](kotani-sunada-standard-realization.md)

## Expansion

Strong isotropy makes the stabilizer of a vertex act as the full symmetric group on its $k$ edges through isometries fixing $\Phi(x)$, and the edge vectors have equal length, so they form a configuration of $k$ equal vectors whose full permutation group is realized in $O(3)$; this forces $k\leq4$, with the vectors spanning a regular simplex in their span, and connectivity with rank-3 periodicity excludes $k\leq2$. One then shows that strong isotropy forces the covering to be the maximal abelian covering of its quotient and the quotient graph to be one of the two graphs above, by counting closed walks and using the harmonic and isotropy characterization of standard realizations. Conversely, both standard realizations are computed explicitly and their symmetry groups shown to act as required. Prerequisites are the structure of maximal abelian coverings, the characterization of standard realizations by the isotropy identity, and the computation of the automorphism groups of the two nets.

## Sources

- [T. Sunada, Crystals that nature might miss creating, Notices of the American Mathematical Society 55 (2008) 208-215](https://www.ams.org/notices/200802/tx080200208p.pdf)
- [T. Sunada, Topological Crystallography, Surveys and Tutorials in the Applied Mathematical Sciences 6, Springer (2013), Ch. 8](https://doi.org/10.1007/978-4-431-54177-6)
