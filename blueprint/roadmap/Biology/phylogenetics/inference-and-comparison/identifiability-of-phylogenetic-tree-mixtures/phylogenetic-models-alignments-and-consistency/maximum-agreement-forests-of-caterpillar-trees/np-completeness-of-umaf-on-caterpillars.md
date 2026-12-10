# NP-completeness of uMAF on caterpillars

This page is about the computational complexity of deciding whether two caterpillars, the most path-like unrooted binary phylogenetic trees, have an agreement forest with few components. It asks whether the problem stays hard when the input trees are restricted to this simple shape.

**Setting.** An unrooted binary phylogenetic tree $T$ on a taxon set $X$ is a *caterpillar* if every internal vertex lies on a single path. For two unrooted trees $T,T'$ on $X$, an *agreement forest* is a partition of $X$ into blocks $B_1,\dots,B_k$ such that the subtrees $T|B_i$ and $T'|B_i$ are pairwise vertex-disjoint in each tree and $T|B_i=T'|B_i$ for every $i$. Its blocks are also called its *components*. The unrooted maximum agreement forest problem (uMAF) asks for the minimum $k$.

**Theorem.** Even when both input trees are caterpillars, the decision version of uMAF (given caterpillars $T, T'$ on $X$ and an integer $k$, is there an agreement forest of $T$ and $T'$ with at most $k$ components?) is NP-complete.

## Depends on

- [Maximum agreement forest number](../../../kernelization-of-maximum-agreement-forests/tbragreement-forest/maf-number.md)

## Proof depends on

- [Chain preservation theorem for agreement forests](chain-preservation-theorem-for-agreement-forests.md)

## Sources

- S. Kelk and R. Meuwese, "Agreement forests of caterpillar trees: Complexity, kernelization and branching", *Theoretical Computer Science* 1003 (2024), 114608, <https://doi.org/10.1016/j.tcs.2024.114608>. Preprint version: arXiv:2307.12176 (2023), Theorem 2, <https://doi.org/10.48550/arXiv.2307.12176>.
