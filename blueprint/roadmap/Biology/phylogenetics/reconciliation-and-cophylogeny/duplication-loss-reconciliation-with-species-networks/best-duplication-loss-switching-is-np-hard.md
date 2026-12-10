# Best duplication–loss switching is NP-hard

This page asks how hard it is to find, in a rooted phylogenetic network, the switching (the tree that keeps one parent for each hybrid species) whose duplication–loss reconciliation with a given gene tree has the smallest cost.

**Setting.** A rooted phylogenetic network $N$ on label set $X$ is a rooted DAG whose root has outdegree 2, whose other internal nodes are speciation nodes (indegree 1, outdegree 2) or hybridization nodes (indegree 2, outdegree 1), and whose leaves are labelled by $X$. $L(N)$ is its set of leaf labels. A **switching** $S$ of $N$ keeps, for every hybridization node, exactly one incoming edge (then repeatedly switches off edges whose head has only switched-off out-edges). Its switched-on part is a tree. A node of $S$ is switched on if it is not an endpoint of a switched-off edge. A gene tree $G$ is a rooted binary tree whose leaves are labelled by species, and $L(G)$ is its set of leaf labels. When $L(G)\subseteq L(N)$, the LCA reconciliation of $G$ with $S$ maps each leaf of $G$ to the leaf of $S$ with the same label, and maps each internal node $u$ of $G$ to the lowest common ancestor, in the switched-on tree, of the images of its two children. The node $u$ is a duplication when the image of one child lies below or at the image of the other. For positive costs $\delta,\lambda$, $\mathrm{cost}(G,S)=\delta\,d+\lambda\,l$ is the duplication–loss cost of this reconciliation. Here $d$ is its number of duplications, and $l$ is its number of losses, counted on the switched-on paths from the image of each internal node of $G$ to the images of its children, where losses are counted only on switched-on nodes (a hybrid species inherits each gene from one parent).

**Problem (best switching).** Given $N$, $G$ with $L(G)\subseteq L(N)$ and positive costs $\delta,\lambda$, find a switching $S$ of $N$ minimizing $\mathrm{cost}(G,S)$.

**Theorem.** The best-switching problem is NP-hard.

## Expansion

For hardness, since $\delta,\lambda>0$ a switching of cost 0 exists iff $G$ is displayed by $N$, so a polynomial algorithm would solve the NP-hard tree containment problem.

## Sources

- T.-H. To, C. Scornavacca, "Efficient algorithms for reconciling gene trees and species networks via duplication and loss events", BMC Genomics 16(Suppl 10):S6 (2015), Theorem 1, <https://doi.org/10.1186/1471-2164-16-S10-S6>, PMCID: PMC4603766.
