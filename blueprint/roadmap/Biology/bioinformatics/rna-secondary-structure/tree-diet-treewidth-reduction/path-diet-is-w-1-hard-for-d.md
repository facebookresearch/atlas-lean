# Path-Diet is W[1]-hard for d

This page concerns whether Path-Diet, which slims down a given path-decomposition of a graph to a target width while losing the fewest edges, is fixed-parameter tractable in the amount $d$ by which the width must drop.

**Setting.** A path-decomposition $\mathcal T$ of a graph $G$ is a path whose nodes, called bags, are subsets of the vertices of $G$, such that the bags containing any vertex form a contiguous subpath and every edge of $G$ has both endpoints in some bag. The width of $\mathcal T$ is the size of its largest bag minus 1. *Path-Diet*: given a graph $G$, a path-decomposition $\mathcal T$ of $G$ of width $tw$ and a target width $tw'$, remove vertices from bags to reach width $tw'$ while losing the fewest edges (an edge is lost when no remaining bag contains both endpoints); $d=tw-tw'$. A problem is W[1]-hard for a parameter when every problem of the class W[1] reduces to it by a parameterized reduction, so that it has no algorithm running in time $f(d)\,N^{O(1)}$ on inputs of size $N$ unless FPT $=$ W[1].

**Theorem.** Path-Diet is W[1]-hard for $d$.

## Expansion

The proof reduces from Clique on a $\delta$-regular graph with a single full bag: removing $k$ vertices loses exactly $\delta k-\binom k2$ edges if and only if they form a $k$-clique.

## Depends on

- [Tree-diet problem and its coloring dynamic program](tree-diet-problem-and-its-coloring-dynamic-program.md)

## Proof depends on

None.

## Sources

- B. Marchand, Y. Ponty, L. Bulteau, "Tree diet: reducing the treewidth to unlock FPT algorithms in RNA bioinformatics", *Algorithms for Molecular Biology* 17:8 (2022), Theorem 5, <https://doi.org/10.1186/s13015-022-00213-z>, PMCID: PMC8976393.
