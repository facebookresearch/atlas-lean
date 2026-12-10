# Linear-time computation of optimal rootings

This page concerns the computational cost of rooting an unrooted binary gene tree against a rooted binary species tree under the weighted duplication-loss cost. It asks how fast the set of edges carrying a cheapest rooting, and the cheapest cost itself, can be found.

Let $S$ be a rooted binary species tree with root $\top$, and let $a + b$ be the least common ancestor of nodes $a, b$ of $S$. Let $\rho(a,b)$ be the number of edges on the path between $a$ and $b$ in $S$, and let $D(a,b) = 1$ if $a, b$ are comparable (one lies on the path from the other to $\top$) and $0$ otherwise. Put

$$L(a,b) = \rho(a,b) - 2\big(1 - D(a,b)\big).$$

For a rooted binary gene tree $G$ whose leaves are labelled by leaves of $S$, the LCA mapping $M$ sends each leaf to its label and each internal node $v$ with children $w_1, w_2$ to $M(v) = M(w_1) + M(w_2)$. An internal node $v$ is a **duplication** if $M(v) \in \{M(w_1), M(w_2)\}$, and then $\mathrm{dup}(v) = 1$, otherwise $\mathrm{dup}(v) = 0$. It induces $\mathrm{loss}(v) = L(M(w_1), M(w_2))$ **losses**. Leaves have $\mathrm{dup}(v) = \mathrm{loss}(v) = 0$. For fixed reals $\alpha, \beta > 0$, the **weighted mutation cost** is $\sigma = \sum_v \big(\alpha\,\mathrm{dup}(v) + \beta\, \mathrm{loss}(v)\big)$.

Now let $G$ be an unrooted binary gene tree: its internal nodes have degree 3 and its leaves are labelled by leaves of $S$. Rooting $G$ on edge $e$ means placing a new root node $v^*$ on $e$. This gives the rooted tree $G_e$, with LCA mapping $M_e$ and weighted mutation cost $\sigma_e$. Let $\mathrm{Min}_G$ be the set of edges $e$ minimizing $\sigma_e$, and call $\min_e \sigma_e$ the **minimal cost**. Write $|G|$ and $|S|$ for the numbers of nodes of $G$ and $S$.

**Assumptions.** The image $M_e(v^*)$ of the root $v^*$ of $G_e$ is the least common ancestor of all leaf labels of $G$, so it does not depend on $e$. Assume (A1) $S$ and $G$ each have at least one internal node, and (A2) $M_e(v^*) = \top$ for every edge $e$. If (A2) fails, replace $S$ by its subtree rooted at $M_e(v^*)$, which changes no cost.

**Theorem.** Assume (A1) and (A2). Then $\mathrm{Min}_G$ and the minimal cost are computable in $O(\max(|G|, |S|))$ time.

## Depends on

- [Is LCAReconciliation](../lcareconciliation/is-lcareconciliation.md)

## Proof depends on

- [Star-type characterization of optimal rootings](star-type-characterization-of-optimal-rootings.md)

## Sources

- P. Górecki and O. Eulenstein, "Algorithms: simultaneous error-correction and rooting for gene tree reconciliation and the gene duplication problem", BMC Bioinformatics 13 (Suppl 10) (2012), S14, section "Introduction to unrooted reconciliation", the time-complexity paragraph after (M1)–(M2) (constant-time LCA queries after $O(|S|)$ preprocessing, by Bender and Farach-Colton [21]; details in Górecki and Tiuryn 2007), <https://doi.org/10.1186/1471-2105-13-s10-s14>, PMCID: PMC3382441.
