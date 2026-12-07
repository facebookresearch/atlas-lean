# PQ-tree Search is NP-hard

This page is about the complexity of the decision version of PQ-tree Search. In this problem, a PQ-tree encodes the known gene orders of a gene cluster, and the task is to decide whether a new genome holds an approximate instance of the cluster. The question is how hard this decision is.

**Setting.** A **PQ-tree** $T$ on a set of leaves is a rooted ordered tree whose internal nodes are of two kinds. The children of a *P-node* may be permuted arbitrarily, and the children of a *Q-node* may only be reversed. The *frontier* $F(T)$ is the left-to-right sequence of leaf labels. In comparative genomics, a PQ-tree compactly encodes the set of gene orders observed for a gene cluster: its frontiers under all legal reorderings. For $d\ge0$, $T$ is **quasi-equivalent to $T'$ with limit $d$**, written $T\succeq_dT'$, if $T'$ arises from $T$ in three steps: permute the children of some P-nodes, reverse the children of some Q-nodes, then delete at most $d$ leaves and smooth away internal nodes left with fewer than two children. Write $C_d(T)=\{F(T'):T\succeq_dT'\}$.

**PQ-tree Search (decision).** The input is a PQ-tree $T$ with $m$ leaves labelled over $\Sigma_T$; a string (genome) $S\in\Sigma_S^n$, that is, a string of length $n$ over the alphabet $\Sigma_S$; deletion limits $d_T,d_S\in\mathbb N$; and a Boolean substitution relation $h\subseteq\Sigma_S\times\Sigma_T$, which says which characters of $S$ may stand for which leaf labels. The question is whether there is a one-to-one mapping between leaves of $T$ and characters of a substring $S'$ of $S$ that derives $T$ to $S'$ with at most $d_T$ leaves deleted from $T$ and at most $d_S$ characters deleted from $S'$. Here *derives* means: some frontier in $C_{d_T}(T)$, matched under $h$, is obtained from $S'$ by deleting at most $d_S$ characters.

**Theorem.** PQ-tree Search is NP-hard.

## Expansion

*Hardness.* The reduction is from JISP3 (job interval selection with three candidate intervals per job, all of length $2$), which is NP-complete. Pick exactly one interval of each of $\gamma$ colors so that no two chosen intervals intersect. Intervals lie in $[1,L]$. Encode position $p$ as a character $\sigma_p$, and let $S=\sigma_1\sigma_a\sigma_b\sigma_2\sigma_a\sigma_b\cdots\sigma_a\sigma_b\sigma_L$. The tree has a P-node root with one Q-node child $x_i=(x_i^s,x_i^a,x_i^b,x_i^f)$ per color $i$, plus filler leaves that may match any character. The relation $h$ lets $x_i^s$ and $x_i^f$ match the start and end characters of any interval of color $i$, and lets $x_i^a,x_i^b$ match $\sigma_a,\sigma_b$. With $d_T=d_S=0$, a derivation exists iff the instance has a valid selection. So the problem is NP-hard even when no deletions are allowed.

## Sources

- G. R. Zimerman, D. Svetlitsky, M. Zehavi, M. Ziv-Ukelson, "Approximate Search for Known Gene Clusters in New Genomes Using PQ-Trees", arXiv:2007.03589 (2020). <https://doi.org/10.48550/arXiv.2007.03589> — Theorem theorem:up-nph.
