# OLA encoding and decoding run in linear time

This page concerns the cost of computing the ordered leaf attachment (OLA) code of a leaf-ordered rooted binary tree, and of rebuilding the tree from its code, as a function of the number $n$ of leaves.

**Setting.** Let $\widehat{\mathcal{RBT}}_n$ be the set of rooted binary tree topologies with $n\ge2$ leaves labeled $0,1,\dots,n-1$ (equivalently, with a linear order on the leaf set). *Canonical internal labels*: each node gets a clade-founder label (a leaf's own label; for an internal node, the minimum of its children's founder labels), and each internal node is then labeled $-b$, where $b$ is the larger of its two children's founder labels. This assigns the labels $-1,\dots,-(n-1)$ bijectively to the internal nodes, and the internal node labeled $-i$ is the one created when leaf $i$ is attached. The *ordered leaf attachment* (OLA) code of a tree is the vector $(a_1,\dots,a_{n-1})$ in which $a_i$ is the label (leaf label $\ge0$ or canonical internal label $<0$) of the node that becomes the sibling of leaf $i$ when leaf $i$ is attached to the tree built on leaves $0,\dots,i-1$. Let $\mathcal C_{n-1}=\{(a_1,\dots,a_{n-1})\in\mathbb Z^{n-1} : -i<a_i<i\}$. The *OLA encoding* $\Phi:\widehat{\mathcal{RBT}}_n\to\mathcal C_{n-1}$ maps a tree to its OLA code. The *OLA decoding* $\Psi:\mathcal C_{n-1}\to\widehat{\mathcal{RBT}}_n$ starts from the single leaf $0$ and, for $i=1,\dots,n-1$, subdivides the parent edge of the node labeled $a_i$ (a leaf if $a_i\ge0$, an internal node if $a_i<0$) with a new internal node labeled $-i$ and hangs leaf $i$ from it.

**Theorem.** Let $n\ge2$ and consider the OLA encoding $\Phi$ and decoding $\Psi$ between $\widehat{\mathcal{RBT}}_n$ and $\mathcal C_{n-1}$. Both directions run in $O(n)$ time.

## Depends on

- [Rooted binary phylogenetic tree](../../../../Combinatorics/elementary-enumeration/counting-binary-phylogenetic-trees/rooted-binary-tree.md)

## Proof depends on

None.

## Expansion

Canonical labels are computed by one root-ward and one leaf-ward traversal, which gives linear time.

## Sources

- Harry Richman, Cheng Zhang, Frederick A. Matsen, "Vector encoding of phylogenetic trees by ordered leaf attachment", *Bulletin of Mathematical Biology* 88(4) (2026), 58, Theorem 9 and Theorem 10, <https://doi.org/10.1007/s11538-026-01611-9> (preprint arXiv:2503.10169).
