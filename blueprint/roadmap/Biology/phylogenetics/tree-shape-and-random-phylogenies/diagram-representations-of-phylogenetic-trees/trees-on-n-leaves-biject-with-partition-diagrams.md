# Trees on n leaves biject with partition diagrams

This page fixes the number $n$ of leaves. It asks which partition diagrams encode the rooted phylogenetic trees on $[n]$ under the sibling-set encoding, and how to count the trees that have a given number of non-root internal vertices.

**Objects.** A rooted phylogenetic tree on $[n] = \{1,\dots,n\}$ is a rooted tree whose leaves are labelled by $[n]$ and whose internal (non-leaf) vertices each have at least two children; $\mathcal{RP}_n$ is the set of such trees, for $n \ge 2$.

**Labelling (Erdős–Székely, Diaconis–Holmes).** Given $T \in \mathcal{RP}_n$, label internal vertices one at a time: among unlabelled non-root internal vertices whose children are all labelled, pick the one whose children carry the lowest label and give it the next label $n+1, n+2, \dots$. A tree with $\ell$ internal vertices thus has its $m = \ell - 1$ non-root internal vertices labelled $n+1,\dots,n+m$; the root stays unlabelled. The sibling-set map sends $T$ to the set partition of $[n+m]$ whose blocks are the sibling sets (the children of each internal vertex).

**Partitions.** A partition of $[t]$ is a set of non-empty, pairwise disjoint blocks whose union is $[t]$; $\ell(\pi)$ is the number of blocks of $\pi$. Let $\Lambda^{(\ge2)}_{[n]}$ be the set of partitions $\pi$ of $[n+m]$, for some $0 \le m \le n-2$, into blocks of size at least $2$ with $\ell(\pi) = m + 1$.

**Partition diagrams.** A partition diagram for a partition $\pi$ of $[n+m]$ has $n$ nodes along the top, numbered left to right $1,\dots,n$, and $m$ nodes along the bottom, numbered right to left $n+1,\dots,n+m$. Two nodes are joined when their labels lie in the same block of $\pi$. $\mathcal D^{(\ge2)}_{[n]}$ is the set of partition diagrams with $n$ top nodes and $t - n$ bottom nodes whose partition $\pi$ of $[t]$ lies in $\Lambda^{(\ge2)}_{[n]}$.

**Partial Bell polynomials.** The partial Bell polynomial $B_{t,\ell}(x_1,\dots,x_{t-\ell+1})$ has monomial coefficients that count the partitions of $[t]$ into $\ell$ blocks with given frequencies of block sizes. Setting $x_1 = 0$ and every other $x_i = 1$ counts the partitions of $[t]$ into $\ell$ blocks of size at least $2$.

**Theorem.** Under the sibling-set map, $\mathcal{RP}_n$ is in bijection with the partition diagrams $\mathcal D^{(\ge2)}_{[n]}$ built from such partitions, and trees with $n$ leaves and $m$ non-root internal vertices are counted by partitions of $[n+m]$ into $m+1$ blocks of size $\ge 2$ (partial Bell polynomials).

## Sources

- Andrew Francis and Peter D. Jarvis, "Brauer and partition diagram models for phylogenetic trees and forests", *Proceedings of the Royal Society A: Mathematical, Physical and Engineering Sciences* 478 (2022), 20220044, <https://doi.org/10.1098/rspa.2022.0044>. Preprint version: arXiv:2111.15225 (2021), corollary for fixed $n$ of the theorem on trees and partitions with blocks of size at least two, and the count by partial Bell polynomials that follows it, subsection on non-binary trees, <https://doi.org/10.48550/arXiv.2111.15225>.
