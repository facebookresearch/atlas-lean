# Sibling/quasi-sibling leaves in sbTSTC networks

This page is about the local shape of semi-binary tree-sibling time-consistent phylogenetic networks. It asks whether every such network with more than one leaf contains two leaves that hang close together in the network, as siblings or as quasi-siblings.

**Networks.** In a rooted DAG, a *tree node* has in-degree at most $1$, a *hybrid node* has in-degree at least $2$, and a *leaf* has out-degree $0$; $v$ is a *child* of $u$, and $u$ a *parent* of $v$, if $(u,v)$ is an arc. A *phylogenetic network* on $S = \{1, \dots, n\}$ is a rooted DAG in which no tree node has out-degree $1$, every hybrid node has out-degree $1$ with a tree-node child, and the leaves are bijectively labelled by $S$; it is *semi-binary* if every hybrid node has in-degree exactly $2$. Two nodes are *siblings* if they share a parent. A network is *tree-sibling* if every hybrid node has a sibling that is a tree node, and *time consistent* if there is $\tau : V \to \mathbb{N}$ with $\tau(\text{root}) = 0$, $\tau(u) = \tau(v)$ for every arc $(u,v)$ into a hybrid node and $\tau(u) < \tau(v)$ for every arc into a tree node. Write sbTSTC for semi-binary tree-sibling time-consistent networks. A tree node $v$ is a *quasi-sibling* of a tree node $u$ if the parent of $v$ is a hybrid node that is a sibling of $u$.

**Lemma.** Every sbTSTC network with more than one leaf has a pair of leaves that are siblings or quasi-siblings.

## Expansion

Take the internal nodes of maximal time. If none is hybrid, pick one, $u$: a tree-node child of $u$ would have larger time and a hybrid child equal time, so all children of $u$ are leaves, and since $\operatorname{outdeg}(u) \ge 2$ two of them are siblings. If one is a hybrid node $v$, its two parents have the same time as $v$ and, by the tree-sibling property, one parent has a tree child, which must be a leaf $i$ by maximality; the single child $j$ of $v$ is also a leaf, and $j$ is a quasi-sibling of $i$.

## Sources

- G. Cardona, M. Llabrés, F. Rosselló and G. Valiente, "A distance metric for a class of tree-sibling phylogenetic networks", Bioinformatics 24 (2008), 1481–1488, Section 2, Lemma 1, <https://doi.org/10.1093/bioinformatics/btn231>, PMCID: PMC2718672.
