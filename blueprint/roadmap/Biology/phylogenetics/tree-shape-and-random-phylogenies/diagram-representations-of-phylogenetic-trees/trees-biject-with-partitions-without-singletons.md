# Trees biject with partitions without singletons

This page asks which set partitions arise from rooted phylogenetic trees, binary or not, when each tree is encoded by the sibling sets of its canonically labelled vertices, and whether the tree can be recovered from its partition.

**Objects.** A rooted phylogenetic tree on $[n] = \{1,\dots,n\}$ is a rooted tree whose leaves are labelled by $[n]$ and whose internal (non-leaf) vertices each have at least two children; $\mathcal{RP}_n$ is the set of such trees, for $n \ge 2$. These are the non-trivial trees: the trivial tree, a single leaf that is also the root, is not in $\mathcal{RP}_n$.

**Labelling (Erdős–Székely, Diaconis–Holmes).** Given $T \in \mathcal{RP}_n$, label internal vertices one at a time: among unlabelled non-root internal vertices whose children are all labelled, pick the one whose children carry the lowest label and give it the next label $n+1, n+2, \dots$. A tree with $\ell$ internal vertices thus has its $m = \ell - 1$ non-root internal vertices labelled $n+1,\dots,n+m$; the root stays unlabelled.

**Partitions.** A partition of $[t]$ is a set of non-empty, pairwise disjoint blocks whose union is $[t]$; $\ell(\pi)$ is the number of blocks of $\pi$.

**Theorem.** Mapping $T$ to the set partition of $[n+m]$ whose blocks are the sibling sets (the children of each internal vertex) is a bijection between non-trivial rooted phylogenetic trees and partitions of finite sets $[t]$ into blocks of size at least $2$.

## Proof sketch

The labelling is canonical, so a tree determines its partition. Conversely, given a partition of $[t]$ with blocks of size $\ge 2$, set $n = t - \ell + 1$ and rerun the labelling rule on blocks: among unassigned blocks all of whose elements are already available labels (initially $[n]$), the one containing the lowest label is the child set of the next label $n+1, n+2, \dots$; the last remaining block is the root's child set. This inverts the forward map.

## Sources

- Andrew Francis and Peter D. Jarvis, "Brauer and partition diagram models for phylogenetic trees and forests", *Proceedings of the Royal Society A: Mathematical, Physical and Engineering Sciences* 478 (2022), 20220044, <https://doi.org/10.1098/rspa.2022.0044>. Preprint version: arXiv:2111.15225 (2021), theorem on trees and partitions with blocks of size at least two, subsection on non-binary trees, <https://doi.org/10.48550/arXiv.2111.15225>.
