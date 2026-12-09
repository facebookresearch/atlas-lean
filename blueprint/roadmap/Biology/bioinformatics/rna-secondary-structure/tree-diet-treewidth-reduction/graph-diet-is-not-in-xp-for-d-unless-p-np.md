# Graph-Diet is not in XP for d unless P = NP

This page asks whether Graph-Diet, the deletion of a minimum number of edges from a graph so that its treewidth drops to a target value, can be solved in polynomial time for each fixed value of the amount $d$ by which the treewidth must drop.

**Setting.** A tree-decomposition of a graph $G$ is a tree whose nodes, called bags, are subsets of the vertices of $G$, such that the bags containing any vertex induce a connected subtree and every edge of $G$ has both endpoints in some bag. Its width is the size of its largest bag minus 1, and the treewidth $tw$ of $G$ is the minimum width over all tree-decompositions of $G$. *Graph-Diet*: given a graph $G$, a target treewidth $tw'$ and $d=tw-tw'$ where $tw$ is the treewidth of $G$, delete a minimum number of edges so that the remaining graph has treewidth at most $tw'$. An XP algorithm for the parameter $d$ is an algorithm that runs in time $N^{f(d)}$ on inputs of size $N$, for some computable function $f$, that is, in polynomial time for every fixed value of $d$. $\mathrm P$ and $\mathrm{NP}$ are the classes of problems decidable in deterministic and in nondeterministic polynomial time.

**Theorem.** Graph-Diet admits no XP algorithm for the parameter $d$ unless $\mathrm P=\mathrm{NP}$.

## Expansion

The proof is a Turing reduction from computing treewidth: an oracle for Graph-Diet with $d=1$ and zero deleted edges, called for decreasing widths, finds the treewidth.

## Depends on

None.

## Proof depends on

None.

## Sources

- B. Marchand, Y. Ponty, L. Bulteau, "Tree diet: reducing the treewidth to unlock FPT algorithms in RNA bioinformatics", *Algorithms for Molecular Biology* 17:8 (2022), Theorem 2, <https://doi.org/10.1186/s13015-022-00213-z>, PMCID: PMC8976393.
