# PQ-tree Search is FPT in the maximum node degree

This page is about the parameterized complexity of PQ-tree Search, the search in a genome for approximate instances of a gene cluster whose known gene orders a PQ-tree encodes. The question is whether the search becomes efficient when the maximum node degree of the tree is small.

**Setting.** A **PQ-tree** $T$ on a set of leaves is a rooted ordered tree whose internal nodes are of two kinds. The children of a *P-node* may be permuted arbitrarily, and the children of a *Q-node* may only be reversed. The *frontier* $F(T)$ is the left-to-right sequence of leaf labels. For $d\ge0$, $T$ is **quasi-equivalent to $T'$ with limit $d$**, written $T\succeq_dT'$, if $T'$ arises from $T$ in three steps: permute the children of some P-nodes, reverse the children of some Q-nodes, then delete at most $d$ leaves and smooth away internal nodes left with fewer than two children. Write $C_d(T)=\{F(T'):T\succeq_dT'\}$.

**PQ-tree Search.** The input is a PQ-tree $T$ with $m$ leaves labelled over $\Sigma_T$ and maximum node degree $\gamma$ (the largest number of children of a node); a string (genome) $S\in\Sigma_S^n$, that is, a string of length $n$ over the alphabet $\Sigma_S$; deletion limits $d_T,d_S\in\mathbb N$; and a substitution relation $h$ between $\Sigma_S$ and $\Sigma_T$. A one-to-one mapping between leaves of $T$ and characters of a substring $S'$ of $S$ *derives* $T$ to $S'$ with at most $d_T$ leaves deleted from $T$ and at most $d_S$ characters deleted from $S'$ if some frontier in $C_{d_T}(T)$, matched under $h$, is obtained from $S'$ by deleting at most $d_S$ characters. In the *optimization* version $h$ is a substitution score and deletions have costs; the goal is a highest-scoring such derivation. A problem is *fixed-parameter tractable* with parameter $\gamma$ when it can be solved in time $f(\gamma)$ times a polynomial in the input size, for some function $f$.

**Theorem.** PQ-tree Search is fixed-parameter tractable with parameter $\gamma$, with an $O^*(2^\gamma)$ algorithm, where $O^*$ hides factors polynomial in the input size.

## Expansion

The algorithm is the dynamic program of [Optimization PQ-tree Search time and space bound](optimization-pq-tree-search-time-and-space-bound.md). A P-node's children may appear in any order, so its DP runs over subsets $C$ of children already placed, at cost $2^{\gamma}$ per P-node.

## Sources

- G. R. Zimerman, D. Svetlitsky, M. Zehavi, M. Ziv-Ukelson, "Approximate Search for Known Gene Clusters in New Genomes Using PQ-Trees", arXiv:2007.03589 (2020). <https://doi.org/10.48550/arXiv.2007.03589> — Section sec:algorithm (A Parameterized Algorithm), FPT theorem; also the abstract.
