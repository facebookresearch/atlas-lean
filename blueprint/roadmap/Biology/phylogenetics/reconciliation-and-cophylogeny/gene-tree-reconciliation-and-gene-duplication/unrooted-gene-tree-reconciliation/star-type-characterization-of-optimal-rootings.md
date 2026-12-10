# Star-type characterization of optimal rootings

This page concerns rooting an unrooted binary gene tree against a rooted binary species tree under the weighted duplication-loss cost. It asks which edges of the gene tree carry a cheapest rooting, described through labels on a directed version of the tree.

Let $S$ be a rooted binary species tree with root $\top$, and let $a + b$ be the least common ancestor of nodes $a, b$ of $S$. Let $\rho(a,b)$ be the number of edges on the path between $a$ and $b$ in $S$, and let $D(a,b) = 1$ if $a, b$ are comparable (one lies on the path from the other to $\top$) and $0$ otherwise. Put

$$L(a,b) = \rho(a,b) - 2\big(1 - D(a,b)\big).$$

For a rooted binary gene tree $G$ whose leaves are labelled by leaves of $S$, the LCA mapping $M$ sends each leaf to its label and each internal node $v$ with children $w_1, w_2$ to $M(v) = M(w_1) + M(w_2)$. An internal node $v$ is a **duplication** if $M(v) \in \{M(w_1), M(w_2)\}$, and then $\mathrm{dup}(v) = 1$, otherwise $\mathrm{dup}(v) = 0$. It induces $\mathrm{loss}(v) = L(M(w_1), M(w_2))$ **losses**. Leaves have $\mathrm{dup}(v) = \mathrm{loss}(v) = 0$. For fixed reals $\alpha, \beta > 0$, the **weighted mutation cost** is $\sigma = \sum_v \big(\alpha\,\mathrm{dup}(v) + \beta\, \mathrm{loss}(v)\big)$.

Now let $G$ be an unrooted binary gene tree: its internal nodes have degree 3 and its leaves are labelled by leaves of $S$. Rooting $G$ on edge $e$ means placing a new root node $v^*$ on $e$. This gives the rooted tree $G_e$, with LCA mapping $M_e$ and weighted mutation cost $\sigma_e$. Let $\mathrm{Min}_G$ be the set of edges $e$ minimizing $\sigma_e$.

Replace each edge $\{v,w\}$ of $G$ by two arcs $\langle v, w \rangle$ and $\langle w, v \rangle$. Label the arc $\langle v, w \rangle$ with the LCA image of the leaves on $v$'s side, that is, the least common ancestor in $S$ of the labels of the leaves in the part of $G$ that contains $v$ after deleting the edge $\{v,w\}$. For an internal node $v$ with neighbours $w_1, w_2, w_3$, the **star** with centre $v$ consists of the three **outgoing** arcs $\langle v, w_i \rangle$ and the three **incoming** arcs $\langle w_i, v \rangle$, and the edges $\{v, w_i\}$ belong to this star. Stars fall into five types according to which labels equal the species-tree root $\top$. An edge $\{v, w\}$ is **asymmetric** if exactly one of the labels of $\langle v, w \rangle$ and $\langle w, v \rangle$ equals $\top$, and **symmetric** otherwise (both or neither label equals $\top$).

**Assumptions.** The image $M_e(v^*)$ of the root $v^*$ of $G_e$ is the least common ancestor of all leaf labels of $G$, so it does not depend on $e$. Assume (A1) $S$ and $G$ each have at least one internal node, and (A2) $M_e(v^*) = \top$ for every edge $e$. If (A2) fails, replace $S$ by its subtree rooted at $M_e(v^*)$, which changes no cost. Without (A2) the theorem below fails: for $S = ((a,b),c)$ and the unrooted gene tree $G = ab|ab$ (four leaves, two labelled $a$ and two labelled $b$), every arc label lies below $a + b \ne \top$, so no arc is labelled $\top$ and no edge meets either description, although $\mathrm{Min}_G$ is non-empty.

**Theorem.** Assume (A1) and (A2). If $|\mathrm{Min}_G| > 1$, then $\mathrm{Min}_G$ consists of all edges belonging to stars in which all outgoing and at least two incoming arcs are labelled $\top$; if $|\mathrm{Min}_G| = 1$, its edge is the unique symmetric edge lying in a star with exactly two outgoing $\top$ arcs or with all outgoing and exactly one incoming $\top$ arc.

## Depends on

- [Is LCAReconciliation](../lcareconciliation/is-lcareconciliation.md)

## Proof depends on

None.

## Expansion

Rooting moves the single root-mapped node; every arc label is an LCA of a fixed leaf set, so the duplication and loss contributions of all nodes except those near the root are independent of the root position. The star types encode where the root image $\top$ is first reached, and the optimal edges form either a connected plateau of stars with many $\top$ labels or a single symmetric edge.

## Sources

- P. Górecki and O. Eulenstein, "Algorithms: simultaneous error-correction and rooting for gene tree reconciliation and the gene duplication problem", BMC Bioinformatics 13 (Suppl 10) (2012), S14, section "Introduction to unrooted reconciliation", statements (M1)–(M2) (recalled from Górecki and Tiuryn 2007, Theorem 1), <https://doi.org/10.1186/1471-2105-13-s10-s14>, PMCID: PMC3382441.
