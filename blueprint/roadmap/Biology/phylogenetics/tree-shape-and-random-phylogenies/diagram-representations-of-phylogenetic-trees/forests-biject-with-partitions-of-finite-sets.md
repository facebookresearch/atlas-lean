# Forests biject with partitions of finite sets

This page extends the sibling-set encoding of rooted phylogenetic trees to forests, reading singleton blocks as roots. It asks which partitions encode forests, and which ones encode the forests on a given number of leaves.

**Objects.** A rooted phylogenetic tree is a rooted tree with labelled leaves whose internal (non-leaf) vertices each have at least two children. The trivial tree is a single leaf that is also the root. A forest on $[n] = \{1,\dots,n\}$, for $n \ge 1$, is a set of rooted phylogenetic trees, trivial trees allowed, whose leaf sets partition $[n]$. The trivial forest on $[n]$ is the one with all leaves isolated; every other forest is non-trivial.

**Labelling and sibling-set map.** Label the non-leaf vertices of a non-trivial forest on $[n]$ one at a time, as for trees: among unlabelled non-leaf vertices whose children are all labelled, pick the one whose children carry the lowest label and give it the next label $n+1, n+2, \dots$, until a single root is left unlabelled. The sibling-set map sends the forest to the partition whose blocks are the sibling sets (the children of each non-leaf vertex) and one singleton for each other label. These singleton blocks are the labelled roots of the trees of the forest, isolated leaves included.

**Partitions.** A partition of a finite set here is a partition $\pi$ of $[t]$, for some $t \ge 1$, into non-empty, pairwise disjoint blocks. $\ell_{\ge2}(\pi)$ is its number of blocks of size at least $2$. Let

$$\Lambda_{[n]} = \{\pi \text{ a partition of some } [t] : t - \ell_{\ge2}(\pi) + 1 = n\}.$$

**Theorem.** Allowing singleton blocks, read as the roots of the trees of a forest, the set of all forests (of rooted phylogenetic trees with labelled leaves) is in bijection with the set of all partitions of finite sets: the sibling-set map is a bijection from the non-trivial forests onto the partitions that have a block of size at least $2$, and the trivial forest on $[n]$ is sent to the all-singleton partition $\{\{1\},\dots,\{n\}\}$ of $[n]$. Under this map, the non-trivial forests on $n$ leaves are in bijection with the partitions in $\Lambda_{[n]}$ that have a block of size at least $2$.

**Correction to the leaf count.** The source also states that all forests on $n$ leaves are in bijection with $\Lambda_{[n]}$. With its pairing this fails for the trivial forest: the all-singleton partition of $[n]$ has $t = n$ and $\ell_{\ge2} = 0$, so it lies in $\Lambda_{[n+1]}$. The source takes $t > 0$, which leaves $\Lambda_{[1]}$ empty although there is one forest on one leaf, and its proof treats the trivial forest separately without noting this. The statement holds once $t = 0$ (the empty partition) is allowed and the trivial forest on $n$ leaves is paired with the all-singleton partition of $[n-1]$ (the empty partition when $n = 1$). That partition is the one element of $\Lambda_{[n]}$ with no block of size at least $2$, and the trivial forest is the one forest on $n$ leaves that the non-trivial bijection leaves over. This shifted pairing is a correction made here, not the source's construction.

The count uses $\ell_{\ge2}$, not the number of all blocks: only blocks of size at least $2$ are sibling sets of internal vertices, so the relation $n = t - \ell(\pi) + 1$ for trees, where $\ell(\pi)$ counts every block, does not apply once singletons are allowed.

## Sources

- Andrew Francis and Peter D. Jarvis, "Brauer and partition diagram models for phylogenetic trees and forests", *Proceedings of the Royal Society A: Mathematical, Physical and Engineering Sciences* 478 (2022), 20220044, <https://doi.org/10.1098/rspa.2022.0044>. Preprint version: arXiv:2111.15225 (2021), forest–partition theorem, parts (1) and (2), subsection on forests, <https://doi.org/10.48550/arXiv.2111.15225>.
