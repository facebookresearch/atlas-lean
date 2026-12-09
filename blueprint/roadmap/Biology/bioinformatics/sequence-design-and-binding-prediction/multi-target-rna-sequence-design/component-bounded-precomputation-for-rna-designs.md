# Component-bounded precomputation for RNA designs

This page concerns the cost of the precomputation step in Boltzmann sampling of RNA sequences for several target structures. That step computes the partition function over a tree decomposition. The question is how its cost depends on the number of base-pair-connected components inside a bag.

Let $R_1, \dots, R_k$ be secondary structures on positions $1,\dots,n$. A sequence $S \in \{A,C,G,U\}^n$ is a **valid design** if every pair $(i,j) \in \bigcup_\ell R_\ell$ is canonical ($\{S_i, S_j\} \in \{AU, GC, GU\}$). Each feature $F_\ell(S)$ (the energy of $S$ folded into $R_\ell$, and $F_0$ the GC content) is a sum of local contributions $f$, each depending on a set $\mathrm{dep}(f)$ of positions (for the stacking model, the four positions $\{i, i+1, j-1, j\}$ of each stack in some $R_\ell$). For weights $\pi = (\pi_0,\dots,\pi_k) > 0$ the partition function is $Z_\pi = \sum_S \prod_{\ell=0}^{k} \pi_\ell^{-F_\ell(S)}$, the sum over all valid designs $S$.

Let $G_F$ be the **dependency hypergraph** on $\{1,\dots,n\}$ with hyperedges $\mathrm{dep}(f)$. A **tree decomposition** $(T,\chi)$ assigns bags $\chi(v) \subseteq \{1,\dots,n\}$ to nodes of a tree so that every position is in some bag, the bags containing a position form a subtree, and every hyperedge lies in some bag; its **treewidth** is $\max_v |\chi(v)| - 1$.

Let $G_R$ be the **base pair dependency graph** on $\{1,\dots,n\}$ with edges $\bigcup_\ell R_\ell$. A **base-pair-connected component** is a connected component of $G_R$, and a bag contains a component when it contains one of its positions. The **precomputation** is the computation of $Z_\pi$ by message passing over the tree decomposition, done once before any sequence is sampled.

**Proposition.** Given a tree decomposition of $G_F$ of width $w$, the precomputation can be done in time $O(n k\, 2^{w+1} 2^{c})$, where $c \le w+1$ bounds the number of base-pair-connected components in a bag.

## Depends on

- [Tree-decomposition](../../../../GraphTheory/planar-graphs-and-minors/tree-width/tree-decomposition.md)
- [Treewidth FPT Boltzmann sampling of RNA designs](treewidth-fpt-boltzmann-sampling-of-rna-designs.md)

## Proof depends on

- [Treewidth FPT Boltzmann sampling of RNA designs](treewidth-fpt-boltzmann-sampling-of-rna-designs.md)

## Sources

- S. Hammer, W. Wang, S. Will and Y. Ponty, "Fixed-parameter tractable sampling for RNA design with multiple target structures", BMC Bioinformatics 20 (2019), Section "Fixed-parameter tractable (FPT) algorithm", remark after Theorem 1, <https://doi.org/10.1186/s12859-019-2784-7>, PMCID: PMC6482512.
