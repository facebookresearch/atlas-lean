# Time bound for k-NNI error-corrected rooting

This page concerns reconciling an unrooted gene tree that may contain topological errors, by searching over all rootings of all trees a bounded number of nearest-neighbour interchanges away from it. It asks how much time this search for the cheapest weighted duplication-loss cost takes, also when the interchanges are limited to short edges.

Let $S$ be a rooted binary species tree with root $\top$, and let $a + b$ be the least common ancestor of nodes $a, b$ of $S$. Let $\rho(a,b)$ be the number of edges on the path between $a$ and $b$ in $S$, and let $D(a,b) = 1$ if $a, b$ are comparable (one lies on the path from the other to $\top$) and $0$ otherwise. Put

$$L(a,b) = \rho(a,b) - 2\big(1 - D(a,b)\big).$$

For a rooted binary gene tree whose leaves are labelled by leaves of $S$, the LCA mapping $M$ sends each leaf to its label and each internal node $v$ with children $w_1, w_2$ to $M(v) = M(w_1) + M(w_2)$. An internal node $v$ is a **duplication** if $M(v) \in \{M(w_1), M(w_2)\}$, and then $\mathrm{dup}(v) = 1$, otherwise $\mathrm{dup}(v) = 0$. It induces $\mathrm{loss}(v) = L(M(w_1), M(w_2))$ **losses**. Leaves have $\mathrm{dup}(v) = \mathrm{loss}(v) = 0$. For fixed reals $\alpha, \beta > 0$, the **weighted mutation cost** is $\sigma = \sum_v \big(\alpha\,\mathrm{dup}(v) + \beta\, \mathrm{loss}(v)\big)$.

Let $G$ be an unrooted binary gene tree: its internal nodes have degree 3 and its leaves are labelled by leaves of $S$. A **rooting** of $G$ places a new root node on one edge $e$, which gives a rooted tree $G_e$ with weighted mutation cost $\sigma_e$. Write $|G|$ and $|S|$ for the numbers of nodes of $G$ and $S$. A **nearest-neighbour interchange** (NNI) acts on an edge joining two internal nodes: if the subtrees $T_1, T_2$ hang from one end of this centre edge and $T_3, T_4$ from the other, so that the tree is $((T_1,T_2),(T_3,T_4))$, the NNI replaces it by $((T_2,T_3),(T_1,T_4))$. For an integer $k \ge 0$, the **$k$-NNI neighbourhood** of $G$ is the set of unrooted gene trees obtained from $G$ by at most $k$ NNI operations.

**Theorem.** Fix an integer $k \ge 0$. Then the minimum weighted mutation cost over all rootings of all trees in the $k$-NNI neighbourhood of $G$ is computed in $O(|G|^k + \max(|G|,|S|))$ time, which simultaneously roots the gene tree and corrects likely topological errors. If $G$ carries edge lengths, fix a non-negative real threshold $\omega$, call an edge **weak** if its length is less than $\omega$, and let $l$ be the number of weak edges; restricting the NNI operations to weak edges gives $O(l^k + \max(|G|,|S|))$ time.

## Depends on

- [Is LCAReconciliation](../lcareconciliation/is-lcareconciliation.md)
- [Star-type characterization of optimal rootings](star-type-characterization-of-optimal-rootings.md)
- [Constant-time NNI update of optimal rootings](constant-time-nni-update-of-optimal-rootings.md)

## Proof depends on

- [Star-type characterization of optimal rootings](star-type-characterization-of-optimal-rootings.md)
- [Constant-time NNI update of optimal rootings](constant-time-nni-update-of-optimal-rootings.md)

## Sources

- P. Górecki and O. Eulenstein, "Algorithms: simultaneous error-correction and rooting for gene tree reconciliation and the gene duplication problem", BMC Bioinformatics 13 (Suppl 10) (2012), S14, Methods, "Error correction algorithm" (Figure 4) and "General reconstruction problems" (weak edges), <https://doi.org/10.1186/1471-2105-13-s10-s14>, PMCID: PMC3382441.
