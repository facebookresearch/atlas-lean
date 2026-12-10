# Decomposition of the switching cost over blobs

This page asks how the duplication–loss cost of reconciling a gene tree with a switching of a phylogenetic network relates to the biconnected components (blobs) of the network and to the part of the switching inside each of them.

**Setting.** A rooted phylogenetic network $N$ on label set $X$ is a rooted DAG whose root has outdegree 2, whose other internal nodes are speciation nodes (indegree 1, outdegree 2) or hybridization nodes (indegree 2, outdegree 1), and whose leaves are labelled by $X$. $L(N)$ is its set of leaf labels. A **switching** $S$ of $N$ keeps, for every hybridization node, exactly one incoming edge (then repeatedly switches off edges whose head has only switched-off out-edges). Its switched-on part is a tree. A node of $S$ is switched on if it is not an endpoint of a switched-off edge. For nodes $x,y$ of $S$ we write $y<x$ when there is a nonempty path of switched-on edges from $x$ to $y$. A gene tree $G$ is a rooted binary tree whose leaves are labelled by species, and $L(G)$ is its set of leaf labels. When $L(G)\subseteq L(N)$, the LCA reconciliation of $G$ with $S$ maps each leaf of $G$ to the leaf of $S$ with the same label, and maps each internal node $u$ of $G$ to the lowest common ancestor, in the switched-on tree, of the images of its two children. The node $u$ is a duplication when the image of one child lies below or at the image of the other. For positive costs $\delta,\lambda$, the cost of an LCA reconciliation $\beta$ is $\mathrm{cost}(\beta)=\delta\,d+\lambda\,l$. Here $d$ is its number of duplications, and $l$ is its number of losses, counted on the switched-on paths from the image of each internal node to the images of its children, where losses are counted only on switched-on nodes (a hybrid species inherits each gene from one parent). $\mathrm{cost}(G,S)$ is this cost for the LCA reconciliation of $G$ with $S$.

Assume that $G$ has no internal node $u$ with $|L(G_u)|=1$, where $G_u$ is the subtree of $G$ rooted at $u$. Otherwise, first replace each such subtree $G_u$ by a leaf carrying its unique label.

**Blobs.** Each biconnected component $B$ of $N$ has a unique node $r(B)$ without ancestors in $B$, its root. A leaf of $N$ forms a component by itself. For components $B,B'$, $B'$ is below $B$ when it is below $B$ in the tree obtained from $N$ by contracting each component to one node. The elementary network $N(B)$ of a non-leaf component $B$ consists of $B$ and all cut-edges coming out of $B$. A switching of $N(B)$ keeps one incoming edge for each hybridization node of $B$, and its root is $r(B)$.

**Pieces of the gene tree.** For a node $u$ of $G$, $B(u)$ is the lowest biconnected component $B$ of $N$ such that the leaf labels below $r(B)$ contain $L(G_u)$. Refine $G$ into $G_N$ by inserting artificial nodes (indegree and outdegree 1): on each edge from a node $u$ to its child $u'$, insert one node for each component strictly below $B(u)$ and strictly above $B(u')$, ordered from top to bottom and labelled by that component. So each node $u$ of $G_N$ is labelled by a biconnected component $B(u)$. For a non-leaf component $B_i$, let $\mathcal G_{B_i}$ be the maximal connected pieces of $G_N$ whose internal nodes are all labelled $B_i$. Each is a binary tree or an edge. $r(G)$ and $r(H)$ denote the roots of $G$ and of a piece $H$.

**Local cost.** Let $S_i$ be a switching of $N(B_i)$, with root $r(S_i)=r(B_i)$. For a piece $H$, let $\beta^H_{S_i}$ be the LCA reconciliation of $H$ with $S_i$ that maps each leaf $u$ of $H$ to the leaf $r(B(u))$ of $S_i$. Let $\mathrm{dist}(x,y)$ be the number of switched-on non-leaf nodes $z$ of $S_i$ with $y<z\le x$. Define $\mathrm{cost}(H,S_i)=\mathrm{cost}(\beta^H_{S_i})$ if $H$ is a tree and $B_i=B(r(G))$; $\mathrm{cost}(H,S_i)=\mathrm{cost}(\beta^H_{S_i})+\lambda\cdot\mathrm{dist}\bigl(r(S_i),\beta^H_{S_i}(r(H))\bigr)$ if $H$ is a tree and $B_i\ne B(r(G))$; and $\mathrm{cost}(H,S_i)=\lambda\cdot\mathrm{dist}\bigl(r(S_i),r(B(u))\bigr)$ if $H$ is an edge with only leaf $u$.

**Lemma.** Let $B_1,\dots,B_p$ be the non-leaf biconnected components of $N$, and let $S$ be a switching of $N$ that restricts to the switching $S_i$ on the elementary network $N(B_i)$. Then

$$\mathrm{cost}(G,S)=\sum_{i=1}^{p}\sum_{H\in\mathcal G_{B_i}}\mathrm{cost}(H,S_i),$$

so each term depends only on $H$ and the local switching $S_i$.

## Expansion

Every gene node maps into a unique lowest biconnected component containing its clade. The reconciliation restricted to one component only sees the local switching, and losses on paths through a component are charged to that component.

## Sources

- T.-H. To, C. Scornavacca, "Efficient algorithms for reconciling gene trees and species networks via duplication and loss events", BMC Genomics 16(Suppl 10):S6 (2015), Lemma 4, <https://doi.org/10.1186/1471-2164-16-S10-S6>, PMCID: PMC4603766.
