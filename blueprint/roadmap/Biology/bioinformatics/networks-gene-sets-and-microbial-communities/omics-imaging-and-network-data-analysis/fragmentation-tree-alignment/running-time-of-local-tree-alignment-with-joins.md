# Running time of local tree alignment with joins

Two compounds measured by tandem mass spectrometry are compared by aligning their fragmentation trees. Joins allow for undetected intermediate peaks. This page asks how fast the best local alignment score of two such trees can be computed, as a function of their sizes and maximum out-degrees.

A **fragmentation tree** of a compound measured by tandem mass spectrometry is a rooted tree $T = (V, E)$ whose nodes are fragments and whose arcs are labeled by neutral losses (molecular formulas). The children of a node are unordered. Comparing two compounds amounts to aligning their fragmentation trees $T_1 = (V_1, E_1)$ and $T_2 = (V_2, E_2)$. An alignment is a tree whose nodes carry pairs from $(V_1 \cup \{-\}) \times (V_2 \cup \{-\})$, where $-$ is the gap symbol. Projecting onto either coordinate and contracting gap nodes must recover $T_1$ and $T_2$. For a **local** alignment, it must recover an induced subtree of $T_1$ and of $T_2$. The alignment is scored by a similarity $\sigma : (E_1 \cup \{-\}) \times (E_2 \cup \{-\}) \to \mathbb{R}$ on the arcs ending at each aligned node. The score is the sum, over all non-root nodes of the alignment, of $\sigma$ applied to the arc of $T_1$ and the arc of $T_2$ that end in the node's two coordinates, with $-$ when no such arc exists. $\sigma(T_1, T_2)$ denotes the maximum score of a local alignment of $T_1$ and $T_2$. A **join** aligns a path of two arcs in one tree with a single arc of the other tree. The path is scored by its summed loss, and a uniform penalty $\sigma_{\mathrm{join}} \le 0$ applies. A join models an undetected intermediate peak.

Let $n_i = |V_i|$, and let $d_i$ be the maximum out-degree of $T_i$. Let $\Delta = \max(d_1, d_2)$ and $\delta = \min(d_1, d_2)$.

**Theorem.** The maximum score $\sigma(T_1, T_2)$ of a local alignment, with joins, can be computed in time $O(3^{\Delta} \, 2^{\delta} \, \max(\delta, 1) \, n_1 n_2)$. The source prints the factor $\delta$, which makes the bound $0$ in the degenerate case $\delta = 0$, where one tree is a single node. For $\delta \ge 1$ the two forms agree.

## Expansion

For a node $u$, let $C(u)$ be its set of children and $d_u = |C(u)|$. For nodes $u \in V_1$, $v \in V_2$ and child subsets $A \subseteq C(u)$, $B \subseteq C(v)$, let $S_{u,v}[A, B]$ be the best local alignment score of the subtrees at $u$ and $v$ that uses at most the children $A$ and $B$. Then $S(u,v) = S_{u,v}[C(u), C(v)]$, $\sigma(T_1, T_2) = \max_{u,v} S(u,v)$, and $S_{u,v}[A, \emptyset] = S_{u,v}[\emptyset, B] = 0$.

The recurrence takes the maximum of these cases:

- $0$.
- A **match** of arcs $ua$ and $vb$, which adds $S(a,b)$ and $\sigma(ua, vb)$ to the best solution on $A \setminus \{a\}$, $B \setminus \{b\}$.
- A **left deletion** of arc $ua$, which hands a subset $B' \subseteq B$ of $v$'s children to $a$.
- The mirror image of the left deletion.
- The corresponding join cases.

Processing node pairs in postorder and subsets by increasing $|A| + |B|$ makes every referenced entry available. Lemma 1 bounds the work at one node pair by $O(3^{d_u} 2^{d_v} d_v + 2^{d_u} 3^{d_v} d_u)$. The factor $3^{d}$ counts pairs $B' \subseteq B \subseteq C(v)$. Joins are folded in through a "prejoin" table without changing the bound. Summing over all $n_1 n_2$ pairs gives the theorem.

Unordered tree alignment is MAX SNP-hard in general, so some exponential dependence is expected. Here it is confined to the out-degree, which is small for fragmentation trees.

## Sources

- F. Hufsky, K. Dührkop, F. Rasche, M. Chimani, S. Böcker, "Fast alignment of fragmentation trees", Bioinformatics (2012), Section 3, Theorem 1. <https://doi.org/10.1093/bioinformatics/bts207> (PMC3371839)
