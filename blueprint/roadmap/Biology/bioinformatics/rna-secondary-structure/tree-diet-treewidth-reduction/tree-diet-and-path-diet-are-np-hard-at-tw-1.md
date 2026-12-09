# Tree-Diet and Path-Diet are NP-hard at tw' = 1

This page concerns the complexity of Tree-Diet and Path-Diet, which slim down a given tree- or path-decomposition of a graph to a target width while losing the fewest edges, when the target width $tw'$ is taken as the parameter.

**Setting.** A tree-decomposition $\mathcal T$ of a graph $G$ is a tree whose nodes, called bags, are subsets of the vertices of $G$, such that the bags containing any vertex induce a connected subtree and every edge of $G$ has both endpoints in some bag; a path-decomposition is a tree-decomposition whose tree is a path. The width of $\mathcal T$ is the size of its largest bag minus 1. *Tree-Diet* (resp. *Path-Diet*): given a graph $G$, a tree-decomposition (resp. path-decomposition) $\mathcal T$ of $G$ of width $tw$ and a target width $tw'$, remove vertices from bags to reach width $tw'$ while losing the fewest edges (an edge is lost when no remaining bag contains both endpoints). A problem is para-NP-hard for a parameter when it is NP-hard already for some fixed constant value of that parameter.

**Theorem.** Tree-Diet and Path-Diet are para-NP-hard for the target width $tw'$; they are NP-hard already for $tw'=1$.

## Expansion

The proof reduces from Spanning Caterpillar Tree via a path of $n-1$ full bags, where $n$ is the number of vertices of $G$; the given decomposition is the extra constraint that makes $tw'=1$ hard, whereas Graph-Diet with $tw'=1$ is just spanning tree.

## Depends on

- [Tree-diet problem and its coloring dynamic program](tree-diet-problem-and-its-coloring-dynamic-program.md)

## Proof depends on

None.

## Sources

- B. Marchand, Y. Ponty, L. Bulteau, "Tree diet: reducing the treewidth to unlock FPT algorithms in RNA bioinformatics", *Algorithms for Molecular Biology* 17:8 (2022), Theorem 3, <https://doi.org/10.1186/s13015-022-00213-z>, PMCID: PMC8976393.
