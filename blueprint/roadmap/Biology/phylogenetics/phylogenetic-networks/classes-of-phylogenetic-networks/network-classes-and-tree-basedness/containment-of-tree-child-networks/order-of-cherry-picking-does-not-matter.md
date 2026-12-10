# Order of cherry picking does not matter

This page is about cherry-picking networks and the sequences that reduce them. It asks whether the order in which reducible pairs are picked from such a network affects whether the picking can be completed to a shortest reducing sequence.

**Setting.** A (rooted) phylogenetic network on a finite taxon set $X$ is a directed acyclic multigraph with a root of out-degree $1$, leaves of in-degree $1$ bijectively labelled by $X$, tree nodes (in-degree $1$, out-degree $\ge 2$) and reticulations (in-degree $\ge 2$, out-degree $1$). An ordered pair of leaves $(x,y)$ with parents $p_x,p_y$ is a *cherry* if $p_x=p_y$ and a *reticulated cherry* if $p_x$ is a reticulation, $p_y$ is a tree node and $p_y$ is a parent of $p_x$. A *reducible pair* is a cherry or a reticulated cherry. *Reducing* $(x,y)$ deletes $x$ (cherry) or the reticulation edge $p_y p_x$ (reticulated cherry), then suppresses degree-$2$ nodes; it does nothing if $(x,y)$ is neither. A sequence of ordered pairs is *applied* to a network by reducing its pairs in order, each one in the network left by the pairs before it. A sequence $S$ of ordered pairs *reduces* $N$ if applying its pairs in order leaves a single leaf below the root. A *cherry-picking sequence* (CPS) is a sequence of ordered pairs of distinct taxa in which the second coordinate of every pair occurs as a first coordinate later in the sequence, or is the second coordinate of the last pair. A *partial CPS* is a sequence of ordered pairs of distinct taxa that is an initial segment of a CPS. A *cherry-picking network* (CPN) is a network reduced by some CPS. A *minimal CPS* of $N$ is a CPS that reduces $N$ and has the smallest length among all sequences of ordered pairs that reduce $N$.

**Theorem.** If $S$ is a partial CPS each of whose pairs changes the network when applied to a CPN $N$, then some minimal CPS of $N$ starts with $S$. In particular, reducing any reducible pair of a CPN leaves a CPN.

## Expansion

The order-independence statement is proved by showing that the reducible pairs created or destroyed by one reduction only involve the two leaves of that pair, so a pair available now can be moved to the front of any minimal sequence.

## Sources

- R. Janssen and Y. Murakami, *On cherry-picking and network containment*, arXiv:1812.08065 (2018). <https://doi.org/10.48550/arXiv.1812.08065> Theorem 1 (Section 3.1). Published version: Theoretical Computer Science 856 (2021) 121–150, <https://doi.org/10.1016/j.tcs.2020.12.031>.
