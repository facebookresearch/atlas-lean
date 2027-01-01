# Chain reduction changes h by 0 or n-2

This page concerns two rooted binary phylogenetic trees that share a long chain of leaves. It asks how the hybridization number of the two trees relates to that of the smaller trees obtained by cutting the shared chain down to two weighted leaves.

**Definitions.** A rooted binary phylogenetic $X$-tree has leaf set $X$, a root of degree two and all other internal vertices of degree three. A hybridization network $\mathcal H$ on $X$ is a rooted acyclic digraph with leaf set $X$. Its vertices of in-degree at least two are hybridization vertices, and its hybridization number $h(\mathcal H)$ is the number of hybridization vertices. A network displays a tree if the tree can be obtained from the network by deleting a subset of its edges, together with any resulting isolated vertices, and suppressing any degree-two vertex. For two rooted binary $X$-trees $S, T$, $h(S,T)$ is the minimum of $h(\mathcal H)$ over networks displaying both. A forest of $S$ is a collection of vertex-disjoint rooted subtrees of $S$ whose leaf sets partition $X$. An **agreement forest** of $S$ and $T$ is a forest of both. It is **acyclic** if the inheritance graph on its components, ordered by ancestry in $S$ and in $T$, has no directed cycle. A minimum acyclic agreement forest is an acyclic agreement forest with the least possible number of components. A chain is a sequence of leaves $a_1, \dots, a_n$ that hang, in this order, from one path towards the root. It is common if it occurs identically and with the same orientation relative to the root in $S$ and $T$, and it is maximal if it cannot be extended. The weight $n-2$ attached to the new pair $\{a, b\}$ records how many chain leaves were removed. Let $S', T'$ be the trees obtained from $S, T$ by the replacement below.

**Lemma.** *Chain reduction.* Replace a maximal common chain of $n \ge 3$ leaves, identical and identically oriented towards the root in both trees, by two new leaves $a, b$ carrying weight $n-2$; then $h(S,T) = h(S',T')$ if some minimum acyclic agreement forest of $S', T'$ keeps $a$ and $b$ in one component, and $h(S,T) = h(S',T') + (n-2)$ otherwise (then $a, b$ are isolated).

## Depends on

- [Is Rooted Agreement Forest](../../../inference-and-comparison/kernelization-of-maximum-agreement-forests/rooted-spragreement-forest/is-rooted-agreement-forest.md)

## Proof depends on

- [Acyclic agreement forest characterization of h](acyclic-agreement-forest-characterization-of-h.md)

## Remarks

The source's claims beyond the statement above. Each reduction rule runs in polynomial time. Subtree and chain reduction alone are enough to kernelize the problem (Bordewich and Semple 2007b, as reported by the source), so computing the hybridization number is fixed-parameter tractable in $h$ (Bordewich–Linz–St John–Semple, Section 2 and Section 2.1, Remark (ii)).

## Sources

- M. Bordewich, S. Linz, K. St John, C. Semple, "A reduction algorithm for computing the hybridization number of two trees", Evolutionary Bioinformatics Online 3:86–98 (2007), Section 2, Section 2.1 (Chain reduction and Remark (ii)), PMCID PMC2684132.
