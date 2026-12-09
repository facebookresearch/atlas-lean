# Nerve theorem for open good covers

This page concerns an open cover of a paracompact space in which every nonempty finite intersection of cover members is empty or contractible. It asks how the homotopy type of the space compares with that of the geometric realization of the nerve of the cover.

For an indexed family of sets $\mathcal{U} = (U_i)_{i \in I}$ and a nonempty finite subset $\sigma \subseteq I$, write $U_\sigma = \bigcap_{i \in \sigma} U_i$. The [nerve](../simplicial-complexes-from-point-clouds/nerve.md) $N(\mathcal{U})$ is the abstract simplicial complex with vertex set $I$ whose simplices are the nonempty finite subsets $\sigma \subseteq I$ with $U_\sigma \neq \emptyset$. Its geometric realization is written $|N(\mathcal{U})|$, and $\simeq$ denotes homotopy equivalence of topological spaces. A space is contractible when it is homotopy equivalent to a point. A topological space is paracompact when it is Hausdorff and every open cover of it admits a subordinate partition of unity. An open cover of $X$ is a family of open subsets of $X$ whose union is $X$.

**Theorem.** Let $X$ be a paracompact topological space and let $\mathcal{U} = (U_i)_{i \in I}$ be an open cover of $X$ such that for every nonempty finite subset $\sigma \subseteq I$ the intersection $U_\sigma = \bigcap_{i \in \sigma} U_i$ is either empty or contractible. Then the geometric realization $|N(\mathcal{U})|$ of the nerve $N(\mathcal{U})$ is homotopy equivalent to $X$: $|N(\mathcal{U})| \simeq X$.

## Depends on

- [Nerve of a family of sets](../simplicial-complexes-from-point-clouds/nerve.md)

## Proof depends on

- [Nerve of a family of sets](../simplicial-complexes-from-point-clouds/nerve.md)

## Sources

- A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/ATpage.html), Cambridge University Press, 2002, §4G, Corollary 4G.3 (pp. 459–460).
- G. Carlsson, [Topology and data](https://doi.org/10.1090/S0273-0979-09-01249-X), *Bulletin of the American Mathematical Society* 46 (2009), 255–308, Theorem 2.3.
