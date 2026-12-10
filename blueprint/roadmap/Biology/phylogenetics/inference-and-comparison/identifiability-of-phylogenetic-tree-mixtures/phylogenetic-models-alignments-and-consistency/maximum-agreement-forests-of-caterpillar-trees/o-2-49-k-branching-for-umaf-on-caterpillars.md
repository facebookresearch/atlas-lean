# O*(2.49^k) branching for uMAF on caterpillars

This page is about exact parameterized algorithms for agreement forests of two caterpillars. It asks how fast one can decide, as a function of the number of components allowed, whether two caterpillars on the same taxa have a small agreement forest.

**Setting.** An unrooted binary phylogenetic tree $T$ on a taxon set $X$ is a *caterpillar* if every internal vertex lies on a single path. For two unrooted trees $T,T'$ on $X$, an *agreement forest* is a partition of $X$ into blocks $B_1,\dots,B_k$ such that the subtrees $T|B_i$ and $T'|B_i$ are pairwise vertex-disjoint in each tree and $T|B_i=T'|B_i$ for every $i$. Its blocks are also called its *components*. The notation $O^*(f(k))$ means $O(f(k))$ times a factor polynomial in the input size.

**Theorem.** For caterpillars $T,T'$ on $X$ one can decide in $O^*(2.49^k)$ time whether they have an agreement forest with at most $k$ components.

## Depends on

- [Maximum agreement forest number](../../../kernelization-of-maximum-agreement-forests/tbragreement-forest/maf-number.md)

## Proof depends on

None.

## Sources

- S. Kelk and R. Meuwese, "Agreement forests of caterpillar trees: Complexity, kernelization and branching", *Theoretical Computer Science* 1003 (2024), 114608, <https://doi.org/10.1016/j.tcs.2024.114608>. Preprint version: arXiv:2307.12176 (2023), Theorem 5, <https://doi.org/10.48550/arXiv.2307.12176>.
