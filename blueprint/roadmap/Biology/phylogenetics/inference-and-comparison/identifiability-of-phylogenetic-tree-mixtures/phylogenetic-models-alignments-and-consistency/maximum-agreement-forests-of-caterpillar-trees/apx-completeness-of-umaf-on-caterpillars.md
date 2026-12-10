# APX-completeness of uMAF on caterpillars

This page is about how well the minimum number of components of an agreement forest of two caterpillars can be approximated in polynomial time. It asks where this optimisation problem lies among approximation classes when both trees have the simplest, path-like shape.

**Setting.** An unrooted binary phylogenetic tree $T$ on a taxon set $X$ is a *caterpillar* if every internal vertex lies on a single path. For two unrooted trees $T,T'$ on $X$, an *agreement forest* is a partition of $X$ into blocks $B_1,\dots,B_k$ such that the subtrees $T|B_i$ and $T'|B_i$ are pairwise vertex-disjoint in each tree and $T|B_i=T'|B_i$ for every $i$. The unrooted maximum agreement forest problem (uMAF) asks for the minimum $k$.

**Theorem.** Even when both input trees are caterpillars, uMAF, as an optimisation problem, is APX-complete.

## Depends on

- [Maximum agreement forest number](../../../kernelization-of-maximum-agreement-forests/tbragreement-forest/maf-number.md)

## Proof depends on

- [Chain preservation theorem for agreement forests](chain-preservation-theorem-for-agreement-forests.md)

## Sources

- S. Kelk and R. Meuwese, "Agreement forests of caterpillar trees: Complexity, kernelization and branching", *Theoretical Computer Science* 1003 (2024), 114608, <https://doi.org/10.1016/j.tcs.2024.114608>. Preprint version: arXiv:2307.12176 (2023), Theorem 3, <https://doi.org/10.48550/arXiv.2307.12176>.
