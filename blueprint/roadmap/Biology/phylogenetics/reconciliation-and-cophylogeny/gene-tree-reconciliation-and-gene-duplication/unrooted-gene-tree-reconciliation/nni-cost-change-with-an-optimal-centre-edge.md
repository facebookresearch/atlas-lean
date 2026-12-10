# NNI cost change with an optimal centre edge

This page concerns how the cheapest rooting cost of an unrooted gene tree changes under one nearest-neighbour interchange, when the interchanged edge carries a cheapest rooting both before and after. It asks for this cost change in terms of the species-tree images of the four swapped subtrees.

Let $S$ be a rooted binary species tree with root $\top$, and let $a + b$ be the least common ancestor of nodes $a, b$ of $S$. Let $\rho(a,b)$ be the number of edges on the path between $a$ and $b$ in $S$, and let $D(a,b) = 1$ if $a, b$ are comparable (one lies on the path from the other to $\top$) and $0$ otherwise. Put

$$L(a,b) = \rho(a,b) - 2\big(1 - D(a,b)\big).$$

For a rooted binary gene tree $G$ whose leaves are labelled by leaves of $S$, the LCA mapping $M$ sends each leaf to its label and each internal node $v$ with children $w_1, w_2$ to $M(v) = M(w_1) + M(w_2)$. An internal node $v$ is a **duplication** if $M(v) \in \{M(w_1), M(w_2)\}$, and then $\mathrm{dup}(v) = 1$, otherwise $\mathrm{dup}(v) = 0$. It induces $\mathrm{loss}(v) = L(M(w_1), M(w_2))$ **losses**. Leaves have $\mathrm{dup}(v) = \mathrm{loss}(v) = 0$. For fixed reals $\alpha, \beta > 0$, the **weighted mutation cost** is $\sigma = \sum_v \big(\alpha\,\mathrm{dup}(v) + \beta\, \mathrm{loss}(v)\big)$.

Now let $G$ be an unrooted binary gene tree: its internal nodes have degree 3 and its leaves are labelled by leaves of $S$. Rooting $G$ on edge $e$ means placing a new root node $v^*$ on $e$. This gives the rooted tree $G_e$, with LCA mapping $M_e$ and weighted mutation cost $\sigma_e$. Let $\mathrm{Min}_G$ be the set of edges $e$ minimizing $\sigma_e$; these edges are **optimal**, and $\min_e \sigma_e$ is the **optimal cost** of $G$.

**Assumptions.** The image $M_e(v^*)$ of the root of $G_e$ is the least common ancestor of all leaf labels of $G$, so it does not depend on $e$. Assume (A1) $S$ and $G$ each have at least one internal node, and (A2) $M_e(v^*) = \top$ for every edge $e$. If (A2) fails, replace $S$ by its subtree rooted at $M_e(v^*)$, which changes no cost.

**Nearest-neighbour interchange.** Let $e_0 = \{u, u'\}$ be an edge of $G$ joining two internal nodes, where $u$ has the further neighbours $w_1, w_2$ and $u'$ has the further neighbours $w_3, w_4$. For $i = 1, \dots, 4$, let $T_i$ be the subtree of $G$ hanging from $w_i$ away from $e_0$, rooted at $w_i$, and let the **subtree image** $a_i$ be the least common ancestor in $S$ of the leaf labels of $T_i$. Then $G = ((T_1,T_2),(T_3,T_4))$ with **centre edge** $e_0$. One NNI replaces $G$ by $G' = ((T_2,T_3),(T_1,T_4))$, whose centre edge $e_0'$ joins the roots of $(T_2,T_3)$ and $(T_1,T_4)$.

**Cost-difference function.** For nodes $a, b, c$ of $S$ put

$$\phi(a,b,c) = \alpha\big(D(a,b) + D(a+b,c)\big) + \beta\big(L(a,b) + L(a+b,c)\big),$$

the weighted cost of the two internal nodes of a rooted tree $((x,y),z)$ whose parts $x, y, z$ are mapped to $a, b, c$. For nodes $a, b, c, d$ of $S$ put

$$\phi'(a,b,c,d) = \phi(a,b,c+d) + \alpha\,D(c,d) + \beta\,L(c,d),$$

the weighted cost of the three internal nodes of a rooted tree $((x,y),(z,t))$ whose parts $x, y, z, t$ are mapped to $a, b, c, d$, and

$$\Delta_4(a,b,c,d) = \phi'(a,d,b,c) - \phi'(a,b,c,d).$$

**Lemma.** Assume (A1) and (A2). Then, if the centre edge is optimal before and after, the cost changes by an explicit expression in the four subtree images $a_1,\dots,a_4$: if $e_0 \in \mathrm{Min}_G$ and $e_0' \in \mathrm{Min}_{G'}$, then the optimal cost of $G'$ minus the optimal cost of $G$ equals $\Delta_4(a_1,a_2,a_3,a_4)$.

## Depends on

- [Is LCAReconciliation](../lcareconciliation/is-lcareconciliation.md)

## Proof depends on

- [NNI changes only the centre-edge labels](nni-changes-only-the-centre-edge-labels.md)

## Sources

- P. Górecki and O. Eulenstein, "Algorithms: simultaneous error-correction and rooting for gene tree reconciliation and the gene duplication problem", BMC Bioinformatics 13 (Suppl 10) (2012), S14, Methods, "Algorithm", "Computing the optimal cost (f)": Lemma 6, <https://doi.org/10.1186/1471-2105-13-s10-s14>, PMCID: PMC3382441.
