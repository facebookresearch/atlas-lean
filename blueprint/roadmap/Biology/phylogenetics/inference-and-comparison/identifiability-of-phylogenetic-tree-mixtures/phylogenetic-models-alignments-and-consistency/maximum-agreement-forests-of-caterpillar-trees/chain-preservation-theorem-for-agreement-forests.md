# Chain preservation theorem for agreement forests

This page is about maximum agreement forests of two unrooted binary phylogenetic trees on the same taxon set. It asks whether chains of taxa that occur in both trees can be assumed to stay together, each in one block of some maximum agreement forest.

**Setting.** An unrooted binary phylogenetic tree $T$ on a taxon set $X$ is an undirected tree whose internal vertices all have degree 3 and whose leaves are bijectively labelled by $X$. For two unrooted trees $T,T'$ on $X$, an *agreement forest* is a partition of $X$ into blocks $B_1,\dots,B_k$ such that the subtrees $T|B_i$ and $T'|B_i$ are pairwise vertex-disjoint in each tree and $T|B_i=T'|B_i$ for every $i$. A *maximum agreement forest* is an agreement forest with the minimum number $k$ of blocks. For $n\ge2$, a sequence $(\ell_1,\dots,\ell_n)$ of distinct taxa is an *$n$-chain* (a chain of length $n$) of $T$ if there is a walk $p_1,\dots,p_n$ in $T$ such that each $\ell_i$ is adjacent to $p_i$ and $p_2,\dots,p_{n-1}$ are pairwise distinct. The chain is *pendant* in $T$ if $p_1=p_2$ or $p_{n-1}=p_n$. A *common chain* is a sequence of taxa forming the same caterpillar-like path in both trees, that is, an $n$-chain of both $T$ and $T'$. Chains are *taxon-disjoint* if no taxon lies in two of them.

**Theorem.** Let $T,T'$ be unrooted binary phylogenetic trees on $X$. For any set $K$ of taxon-disjoint common chains there is a maximum agreement forest that keeps every chain of length $\ge3$ in $K$ in a single block, and also every $2$-chain in $K$ that is pendant in $T$ or $T'$.

## Depends on

- [Maximum agreement forest number](../../../kernelization-of-maximum-agreement-forests/tbragreement-forest/maf-number.md)

## Proof depends on

None.

## Sources

- S. Kelk and R. Meuwese, "Agreement forests of caterpillar trees: Complexity, kernelization and branching", *Theoretical Computer Science* 1003 (2024), 114608, <https://doi.org/10.1016/j.tcs.2024.114608>. Preprint version: arXiv:2307.12176 (2023), Theorem 1, <https://doi.org/10.48550/arXiv.2307.12176>.
