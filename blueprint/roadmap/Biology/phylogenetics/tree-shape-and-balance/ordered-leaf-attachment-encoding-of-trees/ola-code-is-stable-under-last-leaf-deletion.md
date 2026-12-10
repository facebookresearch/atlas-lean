# OLA code is stable under last-leaf deletion

This page concerns how the ordered leaf attachment (OLA) code of a leaf-ordered rooted binary tree changes when the leaves with the largest labels are deleted, so that only the leaves $0,\dots,k-1$ remain.

**Setting.** Let $\widehat{\mathcal{RBT}}_n$ be the set of rooted binary tree topologies with $n\ge2$ leaves labeled $0,1,\dots,n-1$ (equivalently, with a linear order on the leaf set). *Canonical internal labels*: each node gets a clade-founder label (a leaf's own label; for an internal node, the minimum of its children's founder labels), and each internal node is then labeled $-b$, where $b$ is the larger of its two children's founder labels. This assigns the labels $-1,\dots,-(n-1)$ bijectively to the internal nodes, and the internal node labeled $-i$ is the one created when leaf $i$ is attached. The *ordered leaf attachment* (OLA) code of a tree is the vector $(a_1,\dots,a_{n-1})$ in which $a_i$ is the label (leaf label $\ge0$ or canonical internal label $<0$) of the node that becomes the sibling of leaf $i$ when leaf $i$ is attached to the tree built on leaves $0,\dots,i-1$. For $T\in\widehat{\mathcal{RBT}}_n$ and $2\le k\le n$, the *restriction* $T|_k$ of $T$ to leaves $0,\dots,k-1$ is the tree obtained from $T$ by deleting the leaves $k,\dots,n-1$ and then suppressing every node left with only one child.

**Proposition.** Let $T\in\widehat{\mathcal{RBT}}_n$ have OLA code $(a_1,\dots,a_{n-1})$ and let $2\le k\le n$. The encoding is stable under deleting the last leaf: the code of the restriction to leaves $0,\dots,k-1$ is the corresponding prefix of the code. That is, $T|_k$ has OLA code $(a_1,\dots,a_{k-1})$.

## Depends on

- [Rooted binary phylogenetic tree](../../../../Combinatorics/elementary-enumeration/counting-binary-phylogenetic-trees/rooted-binary-tree.md)

## Proof depends on

None.

## Sources

- Harry Richman, Cheng Zhang, Frederick A. Matsen, "Vector encoding of phylogenetic trees by ordered leaf attachment", *Bulletin of Mathematical Biology* 88(4) (2026), 58, Proposition 8, <https://doi.org/10.1007/s11538-026-01611-9> (preprint arXiv:2503.10169).
