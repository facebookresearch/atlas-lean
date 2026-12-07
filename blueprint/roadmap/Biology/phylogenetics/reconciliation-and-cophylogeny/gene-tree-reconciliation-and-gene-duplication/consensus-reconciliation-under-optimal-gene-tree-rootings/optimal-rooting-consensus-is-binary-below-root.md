# Optimal-rooting consensus is binary below root

This page concerns the tree that summarizes all optimal rootings of an unrooted gene tree in duplication-transfer-loss (DTL) reconciliation. It asks which internal nodes of their strict consensus can have more than two children, and so which subtrees are conserved across the optimal rootings.

Let $G_U$ be an unrooted binary gene tree with $n$ leaves, $S$ a rooted species tree, and fix duplication, transfer and loss costs. A rooting of $G_U$ is a rooted tree obtained by adding a root node on one edge of $G_U$. $\mathrm{Root}(G_U)$ is the set of rootings of $G_U$, and $G_U$ has $|E(G_U)|$ rootings, where $E(G_U)$ is its edge set. For a rooting $G_R$ of $G_U$ let $\mathrm{cost}(G_R, S)$ be the minimum DTL reconciliation cost, and let

$$\mathrm{OptRoot}(G_U, S) = \arg\min_{G_R \in \mathrm{Root}(G_U)} \mathrm{cost}(G_R, S)$$

be the set of optimal rootings. In a rooted tree, an internal node is a node that is not a leaf, a node is binary when it has exactly two children, and the cluster of an internal node is the set of leaves of the subtree rooted at that node. The **strict consensus** $SC$ of rooted trees on a common leaf set is the rooted tree whose clusters are exactly the clusters common to all of them. A **consensus reconciliation** consists of $SC$ for the trees in $\mathrm{OptRoot}(G_U, S)$ together with, for every internal node of $SC$, the distributions of its event type (speciation, duplication, transfer) and of its species-tree mapping over the optimal reconciliations of all optimal rootings.

**Lemma.** Every internal node of $SC$ other than its root is binary. Hence each subtree of $SC$ rooted at a non-root internal node has the same topology in every optimal rooting.

The consensus reconciliation summarizes event and mapping distributions at every internal node of $SC$, including its root, which need not represent a conserved subtree.

## Expansion

Fix one optimal rooting $G_R^1$; the other optimal rootings are re-rootings on edges of $G_R^1$. Colour red the edges carrying another optimal root and every edge on the path from the root to such an edge, and colour the other edges green. A subtree of $G_R^1$ containing only green edges appears unchanged in every optimal rooting, so its clusters survive in $SC$ and its nodes stay binary; a non-root node whose subtree contains a red edge loses its cluster in the rooting placed on that edge.

## Sources

- S. Kundu, M. S. Bansal, "On the impact of uncertain gene tree rooting on duplication-transfer-loss reconciliation", BMC Bioinformatics 19(Suppl 9):290 (2018), Lemma 1, <https://doi.org/10.1186/s12859-018-2269-0>, PMCID PMC6101088.
