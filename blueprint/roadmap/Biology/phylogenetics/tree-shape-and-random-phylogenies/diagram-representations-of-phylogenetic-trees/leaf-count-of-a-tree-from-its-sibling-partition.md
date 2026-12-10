# Leaf count of a tree from its sibling partition

This page relates two numbers read from the sibling-set partition of a canonically labelled rooted phylogenetic tree, the size of the labelled set and the number of blocks, to the tree's numbers of leaves and of non-root internal vertices.

**Objects.** A rooted phylogenetic tree on $[n] = \{1,\dots,n\}$ is a rooted tree whose leaves are labelled by $[n]$ and whose internal (non-leaf) vertices each have at least two children; $\mathcal{RP}_n$ is the set of such trees, for $n \ge 2$.

**Labelling (Erdős–Székely, Diaconis–Holmes).** Given $T \in \mathcal{RP}_n$, label internal vertices one at a time: among unlabelled non-root internal vertices whose children are all labelled, pick the one whose children carry the lowest label and give it the next label $n+1, n+2, \dots$. The $m$ non-root internal vertices are thus labelled $n+1,\dots,n+m$; the root stays unlabelled.

**Partitions.** A partition of $[t]$ is a set of non-empty, pairwise disjoint blocks whose union is $[t]$; $\ell(\pi)$ is the number of blocks of $\pi$. The sibling sets of $T$ (the children of each internal vertex, the root included) are the blocks of a partition $\pi(T)$ of $[n+m]$, and each of these blocks has size at least $2$.

**Lemma.** Let $T \in \mathcal{RP}_n$ have $m$ non-root internal vertices, so that $\pi(T)$ is a partition of $[t]$ with $t = n + m$. Then $m = \ell(\pi(T)) - 1$. So a partition $\pi$ of $[t]$ into blocks of size at least $2$, with $\ell(\pi)$ blocks, corresponds to a tree on $n = t - \ell(\pi) + 1$ leaves, with $m = \ell(\pi) - 1$ non-root internal vertices.

## Proof sketch

The blocks are the child sets of the internal vertices, one block for each internal vertex with the root included, so $\ell = m + 1$. The labels are carried by the $n$ leaves and the $m$ non-root internal vertices, so $t = n + m$. The count identity $t = n + m$ and $\ell = m + 1$ gives $n = t - \ell + 1$.

## Sources

- Andrew Francis and Peter D. Jarvis, "Brauer and partition diagram models for phylogenetic trees and forests", *Proceedings of the Royal Society A: Mathematical, Physical and Engineering Sciences* 478 (2022), 20220044, <https://doi.org/10.1098/rspa.2022.0044>. Preprint version: arXiv:2111.15225 (2021), lemma that the number $m$ of non-root internal vertices is one less than the number of blocks, subsection on non-binary trees, <https://doi.org/10.48550/arXiv.2111.15225>.
