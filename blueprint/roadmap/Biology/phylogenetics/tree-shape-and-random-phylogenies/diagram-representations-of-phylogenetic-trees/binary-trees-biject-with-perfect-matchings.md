# Binary trees biject with perfect matchings

This page applies the sibling-set encoding of rooted phylogenetic trees to binary trees, in which every internal vertex has exactly two children. It asks what the encoding gives in that case and how many such trees there are on $n$ leaves.

**Objects.** A rooted phylogenetic tree on $[n] = \{1,\dots,n\}$ is a rooted tree whose leaves are labelled by $[n]$ and whose internal (non-leaf) vertices each have at least two children; $\mathcal{RP}_n$ is the set of such trees, for $n \ge 2$. Binary trees are those whose internal vertices have exactly two children; $\mathcal{RP}^{\mathrm{bin}}_n$ is the set of binary trees in $\mathcal{RP}_n$. A binary tree on $n$ leaves has $n - 2$ non-root internal vertices.

**Labelling (Erdős–Székely, Diaconis–Holmes).** Given $T \in \mathcal{RP}_n$, label internal vertices one at a time: among unlabelled non-root internal vertices whose children are all labelled, pick the one whose children carry the lowest label and give it the next label $n+1, n+2, \dots$. The $m$ non-root internal vertices are thus labelled $n+1,\dots,n+m$; the root stays unlabelled. The sibling-set map sends $T$ to the set partition of $[n+m]$ whose blocks are the sibling sets (the children of each internal vertex).

**Matchings and double factorials.** A perfect matching of $[2n-2]$ is a partition of $[2n-2]$ into blocks of size $2$. For an odd integer $k \ge 1$, $k!!$ is the product $k(k-2)\cdots 3 \cdot 1$ of the odd integers from $1$ to $k$.

**Theorem.** Under the sibling-set map, for binary trees every block has size $2$, recovering the Diaconis–Holmes bijection between rooted binary trees on $n$ leaves and perfect matchings of $[2n-2]$, so $|\mathcal{RP}^{\mathrm{bin}}_n| = (2n-3)!!$.

## Sources

- Andrew Francis and Peter D. Jarvis, "Brauer and partition diagram models for phylogenetic trees and forests", *Proceedings of the Royal Society A: Mathematical, Physical and Engineering Sciences* 478 (2022), 20220044, <https://doi.org/10.1098/rspa.2022.0044>. Preprint version: arXiv:2111.15225 (2021), background section, Diaconis–Holmes correspondence between rooted binary trees and perfect matchings of $[2n-2]$, with the internal vertex labelling algorithm and the count $(2n-3)!!$, <https://doi.org/10.48550/arXiv.2111.15225>.
