# W[1]-hardness of Tree-Diet for the degree at d = 1

This page concerns the complexity of Tree-Diet, which slims down a given tree-decomposition of a graph to a target width while losing the fewest edges, when the parameter is the amount $d$ by which the width must drop, and the role played by the degree of the given decomposition.

**Setting.** A tree-decomposition $\mathcal T$ of a graph $G$ is a tree whose nodes, called bags, are subsets of the vertices of $G$, such that the bags containing any vertex induce a connected subtree and every edge of $G$ has both endpoints in some bag. The width of $\mathcal T$ is the size of its largest bag minus 1. *Tree-Diet*: given a graph $G$, a tree-decomposition $\mathcal T$ of $G$ of width $tw$ and a target width $tw'$, remove vertices from bags to reach width $tw'$ while losing the fewest edges (an edge is lost when no remaining bag contains both endpoints); $d=tw-tw'$. The maximum degree $\Delta$ of $\mathcal T$ is the maximum number of children of any bag of $\mathcal T$. A problem is para-NP-hard for a parameter when it is NP-hard already for some fixed constant value of that parameter; it is W[1]-hard for a parameter when every problem of the class W[1] reduces to it by a parameterized reduction, so that it has no algorithm running in time $f(\Delta)\,N^{O(1)}$ on inputs of size $N$ unless FPT $=$ W[1].

**Theorem.** Tree-Diet is para-NP-hard for $d$; it is W[1]-hard for the maximum degree $\Delta$ of $\mathcal T$ even when $d=1$.

## Expansion

The proof reduces from Multi-Colored Clique with one hub bag and $k$ children.

## Depends on

- [Tree-diet problem and its coloring dynamic program](tree-diet-problem-and-its-coloring-dynamic-program.md)

## Proof depends on

None.

## Sources

- B. Marchand, Y. Ponty, L. Bulteau, "Tree diet: reducing the treewidth to unlock FPT algorithms in RNA bioinformatics", *Algorithms for Molecular Biology* 17:8 (2022), Theorem 4, <https://doi.org/10.1186/s13015-022-00213-z>, PMCID: PMC8976393.
