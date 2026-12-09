# XP algorithm for Path-Diet in the parameter d

This page concerns the time and space needed to solve Path-Diet, which slims down a given path-decomposition of a graph to a target width while losing the fewest edges, when the amount $d$ by which the width must drop is small but the source width is unconstrained.

**Setting.** A path-decomposition $\mathcal T$ of a graph $G$ is a path whose nodes, called bags, are subsets of the vertices of $G$, such that the bags containing any vertex form a contiguous subpath and every edge of $G$ has both endpoints in some bag. The width of $\mathcal T$ is the size of its largest bag minus 1. *Path-Diet*: given a graph $G$ with $n$ vertices, a path-decomposition $\mathcal T$ of $G$ of width $tw$ and a target width $tw'$, remove vertices from bags to reach width $tw'$ while losing the fewest edges (an edge is lost when no remaining bag contains both endpoints); $d=tw-tw'$. A problem is in XP for $d$ when it can be solved in polynomial time for every fixed value of $d$.

**Theorem.** Path-Diet is in XP for $d$: it can be solved in $O(tw^{2d}n)$ space and $O(tw^{4d}n)$ time.

## Expansion

The algorithm uses that on paths one may restrict to $d$-simple colorings, with at most $d$ red and $d$ orange vertices per bag, which bounds the number of table entries by a polynomial of degree $O(d)$ in $tw$.

## Depends on

- [Tree-diet problem and its coloring dynamic program](tree-diet-problem-and-its-coloring-dynamic-program.md)

## Proof depends on

- [Tree-diet problem and its coloring dynamic program](tree-diet-problem-and-its-coloring-dynamic-program.md)

## Sources

- B. Marchand, Y. Ponty, L. Bulteau, "Tree diet: reducing the treewidth to unlock FPT algorithms in RNA bioinformatics", *Algorithms for Molecular Biology* 17:8 (2022), Theorem 8 and Proposition 2, <https://doi.org/10.1186/s13015-022-00213-z>, PMCID: PMC8976393.
