# Constant-time NNI update of optimal rootings

This page concerns how the cheapest rootings of an unrooted gene tree change when one nearest-neighbour interchange is applied to it. It asks how quickly the set of optimal root edges and the optimal cost of the new tree can be recomputed from data already stored for the old tree.

Let $S$ be a rooted binary species tree with root $\top$, and let $a + b$ be the least common ancestor of nodes $a, b$ of $S$. Let $\rho(a,b)$ be the number of edges on the path between $a$ and $b$ in $S$, and let $D(a,b) = 1$ if $a, b$ are comparable (one lies on the path from the other to $\top$) and $0$ otherwise. Put

$$L(a,b) = \rho(a,b) - 2\big(1 - D(a,b)\big).$$

For a rooted binary gene tree $G$ whose leaves are labelled by leaves of $S$, the LCA mapping $M$ sends each leaf to its label and each internal node $v$ with children $w_1, w_2$ to $M(v) = M(w_1) + M(w_2)$. An internal node $v$ is a **duplication** if $M(v) \in \{M(w_1), M(w_2)\}$, and then $\mathrm{dup}(v) = 1$, otherwise $\mathrm{dup}(v) = 0$. It induces $\mathrm{loss}(v) = L(M(w_1), M(w_2))$ **losses**. Leaves have $\mathrm{dup}(v) = \mathrm{loss}(v) = 0$. For fixed reals $\alpha, \beta > 0$, the **weighted mutation cost** is $\sigma = \sum_v \big(\alpha\,\mathrm{dup}(v) + \beta\, \mathrm{loss}(v)\big)$.

Now let $G$ be an unrooted binary gene tree: its internal nodes have degree 3 and its leaves are labelled by leaves of $S$. Rooting $G$ on edge $e$ means placing a new root node $v^*$ on $e$. This gives the rooted tree $G_e$, with LCA mapping $M_e$ and weighted mutation cost $\sigma_e$. Let $\mathrm{Min}_G$ be the set of edges $e$ minimizing $\sigma_e$, and call $\min_e \sigma_e$ the **optimal cost** of $G$. Replace each edge $\{v,w\}$ of $G$ by two arcs $\langle v, w \rangle$ and $\langle w, v \rangle$, and label the arc $\langle v, w \rangle$ with the least common ancestor in $S$ of the labels of the leaves on $v$'s side of the edge. These arcs with their labels form the **labelled arc graph** of $G$. An **LCA query** returns $a + b$ for nodes $a, b$ of $S$.

**Assumptions.** The image $M_e(v^*)$ of the root of $G_e$ is the least common ancestor of all leaf labels of $G$, so it does not depend on $e$. Assume (A1) $S$ and $G$ each have at least one internal node, and (A2) $M_e(v^*) = \top$ for every edge $e$. If (A2) fails, replace $S$ by its subtree rooted at $M_e(v^*)$, which changes no cost.

**Nearest-neighbour interchange.** Let $e_0 = \{u, u'\}$ be an edge of $G$ joining two internal nodes, where $u$ has the further neighbours $w_1, w_2$ and $u'$ has the further neighbours $w_3, w_4$. For $i = 1, \dots, 4$, let $T_i$ be the subtree of $G$ hanging from $w_i$ away from $e_0$, rooted at $w_i$. Then $G = ((T_1,T_2),(T_3,T_4))$ with **centre edge** $e_0$. One NNI replaces $G$ by $G' = ((T_2,T_3),(T_1,T_4))$, whose centre edge joins the roots of $(T_2,T_3)$ and $(T_1,T_4)$. The **new optimal edge set** is $\mathrm{Min}_{G'}$ and the new **cost** is the optimal cost of $G'$.

**Theorem.** Assume (A1) and (A2). Given the labelled arc graph, $\mathrm{Min}_G$, the optimal cost and constant-time LCA queries, the new optimal edge set and cost after one NNI are obtained in constant time by a case analysis on how the centre edge relates to $\mathrm{Min}_G$; that is, $\mathrm{Min}_{G'}$ and the optimal cost of $G'$ are computed in constant time.

## Depends on

- [Is LCAReconciliation](../lcareconciliation/is-lcareconciliation.md)

## Proof depends on

- [Star-type characterization of optimal rootings](star-type-characterization-of-optimal-rootings.md)
- [NNI changes only the centre-edge labels](nni-changes-only-the-centre-edge-labels.md)
- [NNI cost change with an optimal centre edge](nni-cost-change-with-an-optimal-centre-edge.md)

## Expansion

An NNI swaps two subtrees across one edge, leaving every other arc's leaf set and hence label unchanged, which is why updates are local.

## Sources

- P. Górecki and O. Eulenstein, "Algorithms: simultaneous error-correction and rooting for gene tree reconciliation and the gene duplication problem", BMC Bioinformatics 13 (Suppl 10) (2012), S14, Methods, "Algorithm": the claim that the updates (c)–(f) after a single NNI take constant time, shown by Lemmas 1–7, <https://doi.org/10.1186/1471-2105-13-s10-s14>, PMCID: PMC3382441.
