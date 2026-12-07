# Tight node-count bounds for sbTSTC networks

This page counts the nodes of semi-binary tree-sibling time-consistent phylogenetic networks. It asks how many hybrid nodes and internal tree nodes such a network can have for a given number of leaves, and whether these largest counts are reached.

**Networks.** In a rooted DAG, a *tree node* has in-degree at most $1$, a *hybrid node* has in-degree at least $2$, and a *leaf* has out-degree $0$; an *internal tree node* is a tree node that is not a leaf. A *phylogenetic network* on $S = \{1, \dots, n\}$ is a rooted DAG in which no tree node has out-degree $1$, every hybrid node has out-degree $1$ with a tree-node child, and the leaves are bijectively labelled by $S$; it is *semi-binary* if every hybrid node has in-degree exactly $2$. Two nodes are *siblings* if they share a parent. A network is *tree-sibling* if every hybrid node has a sibling that is a tree node, and *time consistent* if there is $\tau : V \to \mathbb{N}$ with $\tau(\text{root}) = 0$, $\tau(u) = \tau(v)$ for every arc $(u,v)$ into a hybrid node and $\tau(u) < \tau(v)$ for every arc into a tree node. Write sbTSTC for semi-binary tree-sibling time-consistent networks. Two networks are *isomorphic* if there is a DAG isomorphism between them that preserves the leaf labels.

**Proposition (size bounds).** Let an sbTSTC network have $n$ leaves, $h$ hybrid nodes and $t$ internal tree nodes. If $n \le 2$ then $h = 0$ and $t = n - 1$; otherwise

$$h \le 2n - 4, \qquad t \le 3n - 6,$$

and both bounds are attained for every $n \ge 3$. In particular there are finitely many sbTSTC networks on a given leaf set up to isomorphism.

## Expansion

Tightness of the bounds is shown by a recursive family $N_3, N_4, \dots$: $N_3$ has $3$ internal tree nodes and $2$ hybrid nodes, and each step adds one leaf, $3$ internal tree nodes and $2$ hybrid nodes while preserving semi-binarity, the tree-sibling property and a time assignment, giving $t = 3(n-2)$ and $h = 2(n-2)$.

## Sources

- G. Cardona, M. Llabrés, F. Rosselló and G. Valiente, "A distance metric for a class of tree-sibling phylogenetic networks", Bioinformatics 24 (2008), 1481–1488, Section 2, Proposition 2 and Example 1, <https://doi.org/10.1093/bioinformatics/btn231>, PMCID: PMC2718672.
