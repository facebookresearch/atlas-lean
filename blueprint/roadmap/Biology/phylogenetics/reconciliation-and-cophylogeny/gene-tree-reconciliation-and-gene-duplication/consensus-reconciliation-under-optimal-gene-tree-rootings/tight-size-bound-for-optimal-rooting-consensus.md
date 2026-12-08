# Tight size bound for optimal-rooting consensus

This page concerns how large the strict consensus of all optimal rootings of an unrooted gene tree can be in duplication-transfer-loss (DTL) reconciliation, given its number of leaves and its number of optimal rootings. The size of this tree measures how close together the optimal roots lie.

Let $G_U$ be an unrooted binary gene tree with $n$ leaves, $S$ a rooted species tree, and fix duplication, transfer and loss costs. A rooting of $G_U$ is a rooted tree obtained by adding a root node on one edge of $G_U$, and $\mathrm{Root}(G_U)$ is the set of rootings of $G_U$. For a rooting $G_R$ of $G_U$ let $\mathrm{cost}(G_R, S)$ be the minimum DTL reconciliation cost, and let

$$\mathrm{OptRoot}(G_U, S) = \arg\min_{G_R \in \mathrm{Root}(G_U)} \mathrm{cost}(G_R, S)$$

be the set of optimal rootings; $k = |\mathrm{OptRoot}(G_U, S)|$ is the number of distinct optimal rootings. In a rooted tree, an internal node is a node that is not a leaf, and the cluster of an internal node is the set of leaves of the subtree rooted at that node. The **strict consensus** $SC$ of the trees in $\mathrm{OptRoot}(G_U, S)$ is the rooted tree whose clusters are exactly the clusters common to all of them (see [Optimal-rooting consensus is binary below root](optimal-rooting-consensus-is-binary-below-root.md)). A placement of $k$ roots on $G_U$ is a choice of the $k$ edges of $G_U$ that carry the optimal roots, and $\lfloor k/2 \rfloor$ is the largest integer not exceeding $k/2$.

**Lemma.** If $G_U$ has $n$ leaves and $k$ distinct optimal rootings, then $SC$ has at most $(n - 1) - \lfloor k/2 \rfloor$ internal nodes, and some placement of $k$ roots on $G_U$ attains this bound.

Optimal rootings are **maximally clustered** when the bound is attained. The plateau property known for reconciliation models without transfers, which keeps all optimal roots together, need not hold once transfers are allowed (as shown for host-symbiont cophylogeny), so the size of $SC$ measures how dispersed the optimal roots are.

## Expansion

Fix one optimal rooting $G_R^1$; the other optimal rootings are re-rootings on edges of $G_R^1$. Colour red the edges carrying another optimal root and every edge on the path from the root to such an edge, and colour the other edges green. A subtree of $G_R^1$ containing only green edges appears unchanged in every optimal rooting, so its clusters survive in $SC$; a non-root node whose subtree contains a red edge loses its cluster in the rooting placed on that edge. Thus $SC$ has $(n-1) - r$ internal nodes, where $r$ counts non-root internal nodes whose subtree contains a red edge. Each such node has two child edges, so two extra roots can share one affected node, giving $r \ge \lfloor k/2 \rfloor$, with equality for a breadth-first placement of the roots just below the root of $G_R^1$.

## Sources

- S. Kundu, M. S. Bansal, "On the impact of uncertain gene tree rooting on duplication-transfer-loss reconciliation", BMC Bioinformatics 19(Suppl 9):290 (2018), Lemma 2, <https://doi.org/10.1186/s12859-018-2269-0>, PMCID PMC6101088.
