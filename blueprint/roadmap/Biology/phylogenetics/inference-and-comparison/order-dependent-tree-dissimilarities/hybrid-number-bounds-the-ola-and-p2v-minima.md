# Hybrid number bounds the OLA and P2V minima

This page compares two measures between two rooted binary phylogenetic trees on the same leaf set, the ordered-leaf-attachment (OLA) measure and the Phylo2Vec (P2V) measure. Each one is minimized over all orderings of the leaves. The page asks how these minima relate to the hybridization number of the two trees.

**Trees and orderings.** Let $X$ be a finite set with $|X| = n$. A rooted binary phylogenetic $X$-tree has a root $\rho$ of out-degree one, leaves bijectively labeled by $X$ and all other vertices of in-degree one and out-degree two. An **ordering** is a bijection $\sigma : X \to \{1, \dots, n\}$. For $Y \subseteq X \cup \{\rho\}$, the restriction $T|Y$ is obtained from the minimal subtree of $T$ that connects $Y$ by suppressing every vertex of in-degree one and out-degree one. Two vertices are siblings if they have a common parent.

**OLA vector.** Label each leaf $x$ by $\sigma(x)$. Let $T_2 \simeq T|\{\rho, \sigma^{-1}(1), \sigma^{-1}(2)\}$ and label the child $u_2$ of $\rho$ in $T_2$ by $-2$. For $i = 3, \dots, n$, obtain $T_i \simeq T|\{\rho, \sigma^{-1}(1), \dots, \sigma^{-1}(i)\}$ from $T_{i-1}$ in two steps. First, subdivide an edge with a new vertex $u_i$, labeled $-i$. Then join $u_i$ to the new leaf $\sigma^{-1}(i)$. Let $s_i$ be the sibling of $\sigma^{-1}(i)$ in $T_i$. Write $f_{\mathrm{OLA}}$ for this labeling. The OLA vector of $T$ under $\sigma$ is $[0, 1, f_{\mathrm{OLA}}(s_3), \dots, f_{\mathrm{OLA}}(s_n)]$.

**P2V vector.** Build $T_2, \dots, T_n$ and $s_3, \dots, s_n$ in the same way, but relabel the interior vertices at each step. In the labeling $f^i_{\mathrm{P2V}}$ of $T_i$, each leaf $x$ has label $\sigma(x)$, and in $T_2$ the vertex $u_2$ has label $3$. For $i \ge 3$, the labels $j = i+1, \dots, 2i-1$ are given out in turn. Label $j$ goes to a vertex among $u_2, \dots, u_i$ that has no label yet but whose two children have labels. Among all such vertices, it goes to the one with the highest-labeled child. The P2V vector of $T$ under $\sigma$ is $[0, 1, f^3_{\mathrm{P2V}}(s_3), \dots, f^n_{\mathrm{P2V}}(s_n)]$.

**Measures.** Let $\Theta \in \{\mathrm{OLA}, \mathrm{P2V}\}$ and let $T, T'$ be two $X$-trees. Then $d^\sigma_\Theta(T, T')$ is the Hamming distance between the $\Theta$ vectors of $T$ and $T'$ under $\sigma$, which is the number of coordinates in which they differ. The minimum over all orderings is $d^*_\Theta(T, T') = \min_\sigma d^\sigma_\Theta(T, T')$.

**Hybridization number.** A rooted binary phylogenetic network on $X$ is a rooted acyclic directed graph without parallel edges. Its root has in-degree zero and out-degree one. Its vertices of out-degree zero are the leaves, have in-degree one and are labeled by $X$. All its other vertices have either in-degree one and out-degree two or in-degree two and out-degree one. $h(T, T')$ is the minimum number of in-degree-two vertices of a rooted binary phylogenetic network on $X$ displaying both $T$ and $T'$.

**Theorem.** For all rooted binary phylogenetic $X$-trees $T, T'$, $d^*_{\mathrm{OLA}}(T, T') \le h(T, T')$ and $d^*_{\mathrm{P2V}}(T, T') \le h(T, T')$ for the ordered-leaf-attachment and Phylo2Vec measures.

## Expansion

Take a maximum acyclic agreement forest and order $X$ so that the components appear in an order compatible with its acyclic inheritance graph, with the leaves of each component consecutive. A common pendant subtree receives identical OLA vector entries in both trees.

## Depends on

- [OLA measure is bounded by the rSPR distance](ola-measure-is-bounded-by-the-rspr-distance.md)

## Proof depends on

- [OLA measure is bounded by the rSPR distance](ola-measure-is-bounded-by-the-rspr-distance.md)

## Sources

- S. Linz, K. St. John, C. Semple and K. Wicke, "Order-dependent dissimilarity measures on phylogenetic trees", *Journal of Mathematical Biology* 92(4) (2026), 53, Theorem thm:hybrid-upper-bound, <https://doi.org/10.1007/s00285-026-02373-7> (preprint arXiv:2507.11254).
