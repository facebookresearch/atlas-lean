# HOP graph diameter is at most n minus 2

This page asks how many HOP rearrangements can be needed, at most, to turn one vector encoding of a rooted binary phylogenetic tree on $n$ taxa into another, for a fixed taxon ordering.

**Trees.** Let $n \ge 2$. A rooted binary phylogenetic tree on $X = \{1,\dots,n\}$ is a rooted tree with $n$ leaves bijectively labelled by $X$, every non-leaf, non-root node of out-degree $2$, and (for convenience) an extra root node of out-degree $1$ above the top split. A taxon ordering is the indexing of the taxa by $1,\dots,n$.

**Tree representations.** A vector $\mathbf v$ over the alphabet $X$ is a *tree representation* if
1. every $i \in X$ occurs exactly twice in $\mathbf v$ (so $\mathbf v$ has length $2n$);
2. $v_1 = 1$;
3. for every $i \in X\setminus\{1\}$, the first occurrence of $i$ precedes the second occurrence of $i-1$;
4. for every $i \in X\setminus\{1\}$, the second occurrence of $i$ follows the second occurrence of $i-1$.

**HOP rearrangement and HOP distance.** Writing $i$ and $\underline i$ for the first and second occurrence of $i$, a HOP on $i > 1$ moves the first occurrence $i$ to a new position between $v_1 = 1$ and $\underline{i-1}$. The HOP distance $d_{\mathrm{HOP}}(\mathbf u, \mathbf v)$ between two tree representations $\mathbf u$ and $\mathbf v$ on $X$ is the least number of HOPs that transform $\mathbf u$ into $\mathbf v$. The diameter of the graph on tree representations whose edges are single HOPs is the largest HOP distance between two of its vertices.

**Segments and HOP similarity.** Every tree representation can be written $\mathbf u = (\mathbf u_1, \underline 1, \mathbf u_2, \underline 2, \dots, \mathbf u_{n-1}, \underline{n-1}, \underline n)$, where the first segment $\mathbf u_1$ is the block of entries before $\underline 1$ and, for $2 \le i \le n-1$, $\mathbf u_i$ is the (possibly empty) block of entries between $\underline{i-1}$ and $\underline i$. A vector is a subsequence of another if it is obtained from it by deleting zero or more entries, and $|\mathrm{LCS}(\mathbf a, \mathbf b)|$ is the length of a longest vector that is a subsequence of both $\mathbf a$ and $\mathbf b$. The HOP similarity of $\mathbf u$ and $\mathbf v$ is $\mathrm{Sim}_{\mathrm{HOP}}(\mathbf u, \mathbf v) = \sum_{i=1}^{n-1} |\mathrm{LCS}(\mathbf u_i, \mathbf v_i)|$.

**Theorem.** For a fixed taxon ordering, consider the graph on tree representations whose edges are single HOPs; its diameter is at most $n - 2$.

This corrects Proposition 3(2) of the source, which states that the diameter is $n$; its proof uses only that the HOP similarity is non-negative.

## Proof sketch

By the source's Theorem 2, the HOP distance between two representations is $n$ minus their HOP similarity: $d_{\mathrm{HOP}}(\mathbf u, \mathbf v) = n - \mathrm{Sim}_{\mathrm{HOP}}(\mathbf u, \mathbf v)$. The similarity is at least the length of a longest common subsequence of the first segments $\mathbf u_1$ and $\mathbf v_1$ (the entries before the second occurrence of $1$). Both of these contain the first occurrences of $1$ and $2$, in this order, because $v_1 = 1$ by condition 2 and the first occurrence of $2$ precedes $\underline 1$ by condition 3. So the similarity is at least $2$, and this bounds the diameter by $n - 2$ (attained for $2 \le n \le 6$).

## Sources

- Cedric Chauve, Caroline Colijn and Louxin Zhang, "A vector representation for phylogenetic trees", *Philosophical Transactions of the Royal Society B: Biological Sciences* 380 (2025), 20240226, <https://doi.org/10.1098/rstb.2024.0226>. Preprint version: arXiv:2405.07110 (2024), Proposition 3, item 2 (Section 3.3), which states the diameter as $n$, and Theorem 2 (Section 3.3), from which the bound $n-2$ follows, <https://doi.org/10.48550/arXiv.2405.07110>.
