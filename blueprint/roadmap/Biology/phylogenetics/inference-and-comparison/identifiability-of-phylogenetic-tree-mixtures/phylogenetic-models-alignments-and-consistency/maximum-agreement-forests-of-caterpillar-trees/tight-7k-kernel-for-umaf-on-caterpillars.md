# Tight 7k kernel for uMAF on caterpillars

This page is about kernelization of the maximum agreement forest problem when both input trees are caterpillars. It asks how many taxa can remain after two standard reduction rules are applied to exhaustion, measured against the size of a maximum agreement forest.

**Setting.** An unrooted binary phylogenetic tree $T$ on a taxon set $X$ is a *caterpillar* if every internal vertex lies on a single path. For two unrooted trees $T,T'$ on $X$, an *agreement forest* is a partition of $X$ into blocks $B_1,\dots,B_k$ such that the subtrees $T|B_i$ and $T'|B_i$ are pairwise vertex-disjoint in each tree and $T|B_i=T'|B_i$ for every $i$. The unrooted maximum agreement forest problem (uMAF) asks for the minimum $k$. The minimum $k$ minus $1$ equals the tree bisection and reconnection (TBR) distance $d_{TBR}(T,T')$, the minimum number of TBR moves (delete an edge, suppress degree-2 vertices, and reconnect the two resulting trees by a new edge) that turn $T$ into $T'$. A subtree is *pendant* if deleting a single edge detaches it. A *common chain* is a sequence of taxa forming the same caterpillar-like path in both trees. The *subtree reduction* replaces a pendant subtree with at least two taxa that is common to $T$ and $T'$ by a single new taxon. The *common-chain reduction* shortens a common chain of length at least $4$ to length $3$. Both reductions keep the size of a maximum agreement forest, and applied to caterpillars they give caterpillars. A *kernel* is the pair of trees left when both reductions are applied until neither applies.

**Theorem.** For caterpillars, the common-chain and subtree reductions alone give a kernel with at most $7k$ taxa (ignoring additive constants), where $k$ is the size of a maximum agreement forest, $k=d_{TBR}(T,T')+1$, and this bound is tight up to an additive constant.

## Depends on

- [Maximum agreement forest number](../../../kernelization-of-maximum-agreement-forests/tbragreement-forest/maf-number.md)
- [TBR distance](../../../kernelization-of-maximum-agreement-forests/tbragreement-forest/tbr-dist.md)
- [TBR distance equals the maximum agreement forest number](../../../kernelization-of-maximum-agreement-forests/tbragreement-forest/tbr-dist-eq-maf-number.md)

## Proof depends on

- [Chain preservation theorem for agreement forests](chain-preservation-theorem-for-agreement-forests.md)

## Sources

- S. Kelk and R. Meuwese, "Agreement forests of caterpillar trees: Complexity, kernelization and branching", *Theoretical Computer Science* 1003 (2024), 114608, <https://doi.org/10.1016/j.tcs.2024.114608>. Preprint version: arXiv:2307.12176 (2023), Theorem 4, <https://doi.org/10.48550/arXiv.2307.12176>.
