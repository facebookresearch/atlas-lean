# Ardila-Klivans: the Bergman fan of the complete graph is the space of ultrametrics

The Bergman fan of the graphical matroid of the complete graph, a tropical linear space, is exactly the set of dissimilarity vectors satisfying the ultrametric condition on every triangle; its coarse subdivision decomposes it by equidistant tree type, and its fine subdivision by ranked merge orders.

Let $M$ be a loopless matroid on a finite set $E$. Its Bergman fan is $\mathcal B(M)=\{w\in\mathbb R^E:\ \text{for every circuit }C,\ \max_{e\in C}w_e\text{ is attained at least twice}\}$, with the max convention. Its fine subdivision has cones $\mathrm{cone}(-e_{F_1},\dots,-e_{F_r})+\mathbb R e_E$ indexed by chains of flats $\emptyset\subsetneq F_1\subsetneq\cdots\subsetneq F_r\subsetneq E$, where $e_F$ is the indicator vector of $F$; the coarse subdivision is the coarsest one compatible with the polyhedral structure induced by the circuits. For $n\ge3$, $M(K_n)$ is the graphical matroid on the edge set $\{ij\}$ of $K_n$, whose circuits are the cycles and whose flats correspond to set partitions of $[n]$.

**Theorem (Ardila–Klivans, 2006).** Under the hypotheses above, for every loopless matroid $M$ the fine subdivision of $\mathcal B(M)$ is a fan whose link (modulo $\mathbb R e_E$) is the order complex of the proper part of the lattice of flats, and for $M=M(K_n)$

$$
\mathcal B(M(K_n))=\Big\{w\in\mathbb R^{\binom{[n]}2}:\ \max\{w_{ij},w_{jk},w_{ik}\}\text{ is attained at least twice for all distinct }i,j,k\Big\},
$$

The displayed set is the space of ultrametrics in the extended sense, $w_{ik}\le\max\{w_{ij},w_{jk}\}$ for all $i,j,k$, with lineality space $\mathbb R e_E$. In the coarse subdivision the cones correspond to combinatorial types of rooted equidistant trees, while the cones of the fine subdivision correspond to chains of set partitions, that is, to equidistant trees together with the order of their merge heights. Consequently the space of such trees, modulo lineality and scaling, is homotopy equivalent to a wedge of $(n-1)!$ spheres of dimension $n-3$.

## Depends on

- [Initial-ideal characterization of tropical varieties](../../../../AlgebraicGeometry/nonarchimedean-geometry/tropical-geometry/monomial-free-initial-ideal-characterization-of-tropicalization.md)

## Proof depends on

- [Initial-ideal characterization of tropical varieties](../../../../AlgebraicGeometry/nonarchimedean-geometry/tropical-geometry/monomial-free-initial-ideal-characterization-of-tropicalization.md)
- [Ultrametrics satisfy the four-point condition](../../splits-and-quartets/splits-compatibility-ultrametrics-and-upgma/four-point-condition.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Bergman fans of matroids as tropical linear spaces and their fine subdivision by chains of flats.
2. Circuits of M(K_n) and reduction of the circuit condition to triangles.
3. Identification with equidistant tree space and the homotopy type of the partition lattice.

## Sources

- [F. Ardila and C. J. Klivans, *The Bergman complex of a matroid and phylogenetic trees*, Journal of Combinatorial Theory, Series B (2006)](https://doi.org/10.1016/j.jctb.2005.06.004)
