# Clar sets, Clar number and Fries number

A Clar set of a benzenoid system is a set of pairwise disjoint hexagons whose removal leaves a graph with a perfect matching, and the Clar number of a Kekuléan benzenoid system is the largest size of one; the Fries number of a Kekuléan benzenoid system or of a fullerene is the largest number of hexagons alternating for a single Kekulé structure.

Use benzenoid systems $B=(V,E)$, their set $\mathcal H$ of hexagons, Kekulé structures and $M$-alternating cycles as in [Benzenoid system and Kekulé structures](benzenoid-system-and-kekule-structures.md), and fullerenes $F$ with their Kekulé structures and $M$-alternating faces as in [Fullerene graph](../../../Combinatorics/polytopes-simplicial-complexes/fullerene-polytopes-and-flat-cone-metrics/fullerene-graph.md). For a set $\mathcal S$ of hexagons write $V(\mathcal S)=\bigcup_{s\in\mathcal S}V(s)$.

- A *Clar set* of $B$ is a set $\mathcal S\subseteq\mathcal H$ of pairwise vertex-disjoint hexagons such that $B-V(\mathcal S)$ has a perfect matching; the graph with no vertices counts as having one, and the empty set is a Clar set exactly when $B$ is Kekuléan.
- If $B$ is Kekuléan, its *Clar number* $\operatorname{Cl}(B)$ is the largest size of a Clar set.
- If $B$ is Kekuléan, its *Fries number* $\operatorname{Fr}(B)$ is the largest number of hexagons of $B$ that are $M$-alternating for a single Kekulé structure $M$ of $B$.
- The *Fries number* $\operatorname{Fr}(F)$ of a fullerene $F$ is the largest number of hexagonal faces of $F$ that are $M$-alternating for a single Kekulé structure $M$ of $F$. Every fullerene has a Kekulé structure (by [Petersen's theorem](../../../GraphTheory/matchings-and-flows/petersen-s-theorem/petersen-bridgeless-cubic-has-perfect-ma.md), as a $3$-connected cubic graph is bridgeless), so $\operatorname{Fr}(F)$ is defined.

For benzene $\operatorname{Cl}=\operatorname{Fr}=1$; for naphthalene $\operatorname{Cl}=1$ and $\operatorname{Fr}=2$.

## Depends on

- [Benzenoid system and Kekulé structures](benzenoid-system-and-kekule-structures.md)
- [Fullerene graph](../../../Combinatorics/polytopes-simplicial-complexes/fullerene-polytopes-and-flat-cone-metrics/fullerene-graph.md)

## Proof depends on

- [Petersen's theorem on cubic graphs](../../../GraphTheory/matchings-and-flows/petersen-s-theorem/petersen-bridgeless-cubic-has-perfect-ma.md)

## Sources

- K. Fries, *Über bicyclische Verbindungen und ihren Vergleich mit dem Naphtalin. III. Mitteilung*, Justus Liebigs Annalen der Chemie 454 (1927), no. 1, 121–324, origin of Fries's rule that the preferred Kekulé structure has the largest number of benzenoid rings, after which the Fries number is named (the page locator within the article was not checked against a copy). <https://doi.org/10.1002/jlac.19274540108>
- Pierre Hansen and Maolin Zheng, *The Clar number of a benzenoid hydrocarbon and linear programming*, Journal of Mathematical Chemistry 15 (1994), no. 1, 93–107. <https://doi.org/10.1007/bf01277551>
- Hernán Abeledo and Gary W. Atkinson, *Unimodularity of the Clar number problem*, Linear Algebra and its Applications 420 (2007), no. 2-3, 441–448. <https://doi.org/10.1016/j.laa.2006.07.026>
- P. W. Fowler and J. I. Steer, *The leapfrog principle: a rule for electron counts of carbon clusters*, Journal of the Chemical Society, Chemical Communications (1987), no. 18, p. 1403. <https://doi.org/10.1039/c39870001403>
