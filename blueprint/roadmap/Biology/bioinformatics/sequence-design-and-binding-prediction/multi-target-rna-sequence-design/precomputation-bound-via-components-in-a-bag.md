# Precomputation bound via components in a bag

This page is about the precomputation step of exact Boltzmann sampling of RNA sequences for several target structures, which computes the partition function over a tree decomposition. It asks how the cost of this step depends on how many base-pair-connected groups of positions meet in one bag.

Let $R_1, \dots, R_k$ be secondary structures (sets of base pairs) on positions $1,\dots,n$. A sequence $S \in \{A,C,G,U\}^n$ is a **valid design** if every pair $(i,j) \in \bigcup_\ell R_\ell$ is canonical ($\{S_i, S_j\} \in \{AU, GC, GU\}$). Each feature $F_\ell(S)$ (the energy of $S$ folded into $R_\ell$, and $F_0$ the GC content) is a sum of local contributions $f$, each depending on a set $\mathrm{dep}(f)$ of positions. For weights $\pi = (\pi_0,\dots,\pi_k) > 0$ the target distribution is

$$\mathbb{P}(S \mid \pi) = \frac{1}{Z_\pi}\prod_{\ell=0}^{k} \pi_\ell^{-F_\ell(S)} ,$$

where the partition function $Z_\pi = \sum_{S} \prod_{\ell=0}^{k} \pi_\ell^{-F_\ell(S)}$ sums over all valid designs $S$. The **precomputation** is the computation of $Z_\pi$ (with its intermediate tables) before sequences are drawn.

Let $G_F$ be the **dependency hypergraph** on $\{1,\dots,n\}$ with hyperedges $\mathrm{dep}(f)$. A **tree decomposition** $(T,\chi)$ assigns bags $\chi(v) \subseteq \{1,\dots,n\}$ to nodes of a tree so that every position is in some bag, the bags containing a position form a subtree, and every hyperedge lies in some bag; its **treewidth** (width) is $\max_v |\chi(v)| - 1$. The **base pair dependency graph** $G_R$ is the graph on $\{1,\dots,n\}$ whose edges are the base pairs in $\bigcup_\ell R_\ell$. For a bag $\chi(v)$, count the connected components of $G_R$ that contain at least one position of $\chi(v)$; $c$ is the maximum of this count over all nodes $v$ of $T$.

**Theorem.** Given a tree decomposition of $G_F$ of width $w$, the time to compute the partition function $Z_\pi$, which is the precomputation for exact sampling from $\mathbb{P}(\cdot \mid \pi)$, is bounded as follows: precomputation improvable to $O(n k\, 2^{w+1} 2^{c})$, where $c \le w+1$ bounds the number of base-pair-connected components in a bag.

## Depends on

- [Tree-decomposition](../../../../GraphTheory/planar-graphs-and-minors/tree-width/tree-decomposition.md)

## Proof depends on

- [Treewidth-FPT Boltzmann sampling of RNA designs](treewidth-fpt-boltzmann-sampling-of-rna-designs.md)

## Sources

- S. Hammer, W. Wang, S. Will and Y. Ponty, "Fixed-parameter tractable sampling for RNA design with multiple target structures", BMC Bioinformatics 20 (2019), remark after Theorem 1, proved in Additional file 1, Section J, <https://doi.org/10.1186/s12859-019-2784-7>, PMCID: PMC6482512.
