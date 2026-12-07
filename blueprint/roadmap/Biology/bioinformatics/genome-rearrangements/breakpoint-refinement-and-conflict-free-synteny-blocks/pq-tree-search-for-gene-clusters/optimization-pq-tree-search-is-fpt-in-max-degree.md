# Optimization PQ-tree Search is FPT in max degree

This page is about an exact algorithm for the optimization version of PQ-tree Search. That version looks for the highest-scoring approximate instance, in a genome, of a gene cluster encoded by a PQ-tree. The question is how the cost of the search depends on the maximum node degree of the tree.

**Setting.** A **PQ-tree** $T$ on a set of leaves is a rooted ordered tree whose internal nodes are of two kinds. The children of a *P-node* may be permuted arbitrarily, and the children of a *Q-node* may only be reversed. The *frontier* $F(T)$ is the left-to-right sequence of leaf labels. In comparative genomics, a PQ-tree compactly encodes the set of gene orders observed for a gene cluster: its frontiers under all legal reorderings. For $d\ge0$, $T$ is **quasi-equivalent to $T'$ with limit $d$**, written $T\succeq_dT'$, if $T'$ arises from $T$ in three steps: permute the children of some P-nodes, reverse the children of some Q-nodes, then delete at most $d$ leaves and smooth away internal nodes left with fewer than two children. Write $C_d(T)=\{F(T'):T\succeq_dT'\}$.

**PQ-tree Search.** The input is a PQ-tree $T$ with $m$ leaves labelled over $\Sigma_T$, $m_p$ P-nodes, $m_q$ Q-nodes and maximum node degree $\gamma$; a string (genome) $S\in\Sigma_S^n$ of length $n$; deletion limits $d_T,d_S\in\mathbb N$; and a substitution function $h$ between $\Sigma_S$ and $\Sigma_T$. A one-to-one mapping between leaves of $T$ and characters of a substring $S'$ of $S$ *derives* $T$ to $S'$ when some frontier in $C_{d_T}(T)$, matched under $h$, is obtained from $S'$ by deleting at most $d_S$ characters, with at most $d_T$ leaves deleted from $T$. In the *optimization* version $h$ is a substitution score and deletions have costs; the goal is a highest-scoring such derivation. Here $h(\sigma_t,\sigma_s)$ is the score for substituting $\sigma_s$ by $\sigma_t$, and it is $-\infty$ when that substitution is not allowed. A deletion cost function $\delta$ gives the cost of deleting a character of $S$ or a leaf of $T$ by its label. The score of a derivation is the sum of the scores of all its substitutions and deletions.

**Theorem.** The optimization version is solvable by dynamic programming in

$$O\big(n\,\gamma\,d_T^2d_S^2\,(m_p2^{\gamma}+m_q)\big)\ \text{time and}\ O\big(d_Td_S(mn+2^{\gamma})\big)\ \text{space}.$$

In particular PQ-tree Search is fixed-parameter tractable with parameter $\gamma$, with an $O^*(2^\gamma)$ algorithm, where $O^*$ hides factors polynomial in the input size.

## Expansion

*Algorithm.* The table $A[j,i,k_T,k_S]$ stores the best score of a derivation of the subtree rooted at node $x_j$ to a substring of $S$ starting at position $i$, with exactly $k_T$ tree deletions and $k_S$ string deletions. A Q-node's children must appear in one of two orders, so they are processed left to right, and in reverse, by a sequence-alignment–style DP over $(i,k_T,k_S)$. A P-node's children may appear in any order, so its DP runs over subsets $C$ of children already placed, at cost $2^{\gamma}$ per P-node. Leaves are scored by $h$. Correctness follows by induction on the tree, using the operations that add or remove one child derivation or one deleted character at either end of a partial derivation. Implemented on bacterial genomes, the search finds chromosomal gene-cluster orders rearranged in plasmids.

By comparison, enumerating all reorderings costs $O\big(2^{m_q}(\gamma!)^{m_p}\,nm(d_T+d_S)d_Td_S\big)$. This is super-exponential in $\gamma$, and exponential in $m$ when all internal nodes are P-nodes.

## Sources

- G. R. Zimerman, D. Svetlitsky, M. Zehavi, M. Ziv-Ukelson, "Approximate Search for Known Gene Clusters in New Genomes Using PQ-Trees", arXiv:2007.03589 (2020). <https://doi.org/10.48550/arXiv.2007.03589> — Section “A Parameterized Algorithm” (`sec:algorithm`) and the running-time lemma (`lemma:up-time`). The $O^*(2^{\gamma})$ fixed-parameter result is stated in the abstract.
