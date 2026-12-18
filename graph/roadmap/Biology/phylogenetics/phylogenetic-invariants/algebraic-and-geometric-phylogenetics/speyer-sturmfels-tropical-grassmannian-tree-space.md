# Speyer-Sturmfels: the tropical Grassmannian is the space of phylogenetic trees

The tropicalization of the Grassmannian of 2-planes in n-space is the space of phylogenetic trees: its points are exactly the dissimilarity vectors satisfying the tropical Plücker relations, which are the four-point condition, and its fan structure records the tree topologies.

Let $n\ge4$, let $I_{2,n}\subseteq\mathbb C[p_{ij}:1\le i<j\le n]$ be the Plücker ideal of the Grassmannian $\mathrm{Gr}(2,n)$, and let $\mathcal G_{2,n}\subseteq\mathbb R^{\binom n2}$ be its tropical variety, the set of weight vectors $d$ whose initial ideal $\mathrm{in}_d(I_{2,n})$ contains no monomial, with the convention that initial forms keep the terms of maximal weight. Its lineality space is the $n$-dimensional space of vectors $(a_i+a_j)_{i<j}$.

**Theorem (Speyer–Sturmfels, 2004).** Under the hypotheses above, $d\in\mathcal G_{2,n}$ if and only if for all distinct $i,j,k,l$ the maximum below is attained at least twice; equivalently $d$ is a tree metric after adding a vector of the form $(a_i+a_j)_{i<j}$:

$$
\max\{\,d_{ij}+d_{kl},\ d_{ik}+d_{jl},\ d_{il}+d_{jk}\,\}\ \text{is attained at least twice}.
$$

The cones of $\mathcal G_{2,n}$ modulo its lineality space correspond to the combinatorial types of trees with $n$ labelled leaves, so $\mathcal G_{2,n}$ is a fan realization of the space of phylogenetic trees; this fan structure is different from the CAT(0) geometry of BHV tree space.

## Depends on

- [Buneman's four-point theorem](../../../../GraphTheory/graph-families-and-operations/tree-metrics-and-the-four-point-condition/is-tree-metric-iff-four-point-condition.md)

## Proof depends on

- [Initial-ideal characterization of tropical varieties](../../../../AlgebraicGeometry/nonarchimedean-geometry/tropical-geometry/monomial-free-initial-ideal-characterization-of-tropicalization.md)
- [Buneman's four-point theorem](../../../../GraphTheory/graph-families-and-operations/tree-metrics-and-the-four-point-condition/is-tree-metric-iff-four-point-condition.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Tropical varieties via initial ideals and the Plucker ideal of Gr(2,n).
2. Tropical three-term Plucker relations equal the four-point condition.
3. Identification of the tropical Grassmannian fan with the space of trees; general Gr(d,n) results.

## Sources

- [D. Speyer and B. Sturmfels, *The tropical Grassmannian*, Advances in Geometry (2004)](https://doi.org/10.1515/advg.2004.023)
