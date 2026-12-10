# Computing the minimum HOP measure is NP-hard

This page is about the computational complexity of the HOP measure between two rooted binary phylogenetic trees, minimized over all orderings of the leaves. It asks how hard it is to compute this minimum.

**Trees and orderings.** Let $X$ be a finite set with $|X| = n$. A rooted binary phylogenetic $X$-tree has a root $\rho$ of out-degree one, leaves bijectively labeled by $X$ and all other vertices of in-degree one and out-degree two. An **ordering** is a bijection $\sigma : X \to \{1, \dots, n\}$.

**HOP vector.** Label each leaf $x$ by $\underline{\sigma(x)}$. For a vertex $v$ let $m(v)$ be the smallest leaf label below $v$; label each internal non-root vertex $v$ with children $v_1, v_2$ by $\max\{m(v_1), m(v_2)\}$, and label $\rho$ by $1$. This puts the non-leaf vertices in bijection with $\{1, \dots, n\}$. For $i = 1, \dots, n$ let $P_i$ be the path from the non-leaf vertex labeled $i$ to the leaf labeled $\underline i$, and let $\mathbf v_i$ be the sequence of labels of the interior vertices of $P_i$. The HOP vector is $[1, \mathbf v_1, \underline 1, \mathbf v_2, \underline 2, \dots, \mathbf v_{n-1}, \underline{n-1}, \underline n]$. For two trees $T, T'$ with HOP blocks $\mathbf u_i, \mathbf v_i$ under $\sigma$,

$$d^\sigma_{\mathrm{HOP}}(T, T') = (n-1) - \sum_{i=1}^{n-1} \big|\mathrm{LCS}(\mathbf u_i, \mathbf v_i)\big|,$$

where LCS is a longest common subsequence. The **HOP measure** is $d^*_{\mathrm{HOP}}(T, T') = \min_\sigma d^\sigma_{\mathrm{HOP}}(T, T')$.

**Hybridization number.** A rooted binary phylogenetic network on $X$ is a rooted acyclic directed graph without parallel edges. Its root has in-degree zero and out-degree one. Its vertices of out-degree zero are the leaves, have in-degree one and are labeled by $X$. All its other vertices have either in-degree one and out-degree two or in-degree two and out-degree one. $h(T, T')$ is the minimum number of in-degree-two vertices of a rooted binary phylogenetic network on $X$ displaying both $T$ and $T'$.

**Theorem.** Let the input be two rooted binary phylogenetic $X$-trees $T, T'$, and let the task be to compute $d^*_{\mathrm{HOP}}(T, T')$. Since computing $h$ is NP-hard, computing $d^*_{\mathrm{HOP}}$ is NP-hard.

## Depends on

- [Minimum HOP measure equals the hybrid number](minimum-hop-measure-equals-the-hybrid-number.md)

## Proof depends on

- [Minimum HOP measure equals the hybrid number](minimum-hop-measure-equals-the-hybrid-number.md)

## Sources

- S. Linz, K. St. John, C. Semple and K. Wicke, "Order-dependent dissimilarity measures on phylogenetic trees", *Journal of Mathematical Biology* 92(4) (2026), 53, Section 1 (Introduction), <https://doi.org/10.1007/s00285-026-02373-7> (preprint arXiv:2507.11254).
