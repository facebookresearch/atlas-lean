# Finite circuit elimination does not axiomatise infinite matroids

**Setting.** Let $E$ be a set and $\mathcal{C} \subseteq 2^E$. Write $\mathcal{I}$ for the sets containing no member of $\mathcal{C}$. The source's circuit axioms are:

- **(C1)** $\emptyset \notin \mathcal{C}$.
- **(C2)** No member of $\mathcal{C}$ is a subset of another.
- **(C3)** Whenever $X \subseteq C \in \mathcal{C}$ and $(C_x \mid x \in X)$ is a family in $\mathcal{C}$ with $x \in C_y \iff x = y$ for all $x, y \in X$, then for every $z \in C \setminus \bigcup_{x \in X} C_x$ there is a $C' \in \mathcal{C}$ with $z \in C' \subseteq (C \cup \bigcup_{x \in X} C_x) \setminus X$.
- **(CM)** $\mathcal{I}$ satisfies **(M)**: whenever $I \subseteq X \subseteq E$ with $I \in \mathcal{I}$, the set $\{I' \in \mathcal{I} \mid I \subseteq I' \subseteq X\}$ has a maximal element.

*Finite circuit elimination* is (C3) restricted to $|X| = 1$, the usual (strong) circuit elimination axiom of finite matroid theory. A *circuit* of a matroid is a minimal dependent set.

The *Bean graph* is the graph formed by two disjoint rays $R$ and $S$, with starting vertices $u \in R$ and $v \in S$, together with every edge from $v$ to a vertex of $R$; a *ray* is a one-way infinite path. The *elementary algebraic cycles* of a graph are the edge sets of its finite cycles and of its double rays, a *double ray* being a two-way infinite path.

**Theorem.** Let $\mathcal{C}$ be the set of elementary algebraic cycles of the Bean graph. Then $\mathcal{C}$ satisfies (C1), (C2), (CM) and finite circuit elimination, but not (C3), and $\mathcal{C}$ is not the set of circuits of a matroid.

So on an infinite ground set the elimination axiom cannot be weakened to its finite, pairwise form: the weaker system admits a set system that is no matroid. The source proves the matching failure in each of its other axiomatisations as well, each time of exactly one axiom.

## Depends on

- [Matroids given by rank functions](../representability-of-matroids/matroids-given-by-rank-functions.md)

## Proof depends on

- That a set of circuits satisfying the circuit axioms has its independent sets satisfying the independence axioms, and conversely (the source's Theorem 4.3), which is what turns the failure of (C3) into the failure to be a matroid. It has no page here.

## Expansion

The source proves the six parts of its example by direct analysis of the Bean graph, exhibiting the family of circuits whose infinite elimination fails; that this leaves no matroid follows from the failure of (C3) through its Theorem 4.3(i). The parts beyond the circuit axioms are stated there in terms of its independence, basis, closure and relative-rank axiomatisations, which have no pages here; pages for those axiom systems, and for Theorem 4.3, would let each part be stated separately rather than summarised. The criterion identifying which graphs' elementary algebraic cycles form a matroid is its Theorem 2.5, credited to Higgs.

## Sources

- H. Bruhn, R. Diestel, M. Kriesell, R. Pendavingh and P. Wollan, "Axioms for infinite matroids", *Advances in Mathematics* 239 (2013), 18–46, doi:[10.1016/j.aim.2013.01.011](https://doi.org/10.1016/j.aim.2013.01.011); read in [arXiv:1003.3919v3](https://arxiv.org/abs/1003.3919v3), whose numbering is used, the published text not having been checked: Section 1.4 for (C1) to (CM) and Section 1 for (M), Section 2.4 for the elementary algebraic cycles, Section 4 for Theorem 4.3, and Section 6 for the formal Bean graph and Example 6.6 with its proof.
