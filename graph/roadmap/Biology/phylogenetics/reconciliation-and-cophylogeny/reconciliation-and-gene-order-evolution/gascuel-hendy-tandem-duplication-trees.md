# Gascuel-Hendy-Jean-Marie-McLachlan combinatorics of tandem duplication trees

Trees that can arise from tandem duplication of repeated segments in a fixed linear order are characterized by a reduction procedure, and they form a vanishing fraction of all rooted binary trees on the segments.

Let $n\ge2$ segments be arranged in a fixed linear order $1,2,\dots,n$ along a chromosome. A rooted duplication tree is a rooted binary tree on $\{1,\dots,n\}$ obtainable by successive tandem duplications, each copying a contiguous block of current segments; let $\mathcal D_n$ be the set of such trees.

**Theorem (Gascuel–Hendy–Jean-Marie–McLachlan, 2003).** Under the hypotheses above, a rooted binary tree $T$ on $1,\dots,n$ lies in $\mathcal D_n$ if and only if it can be reduced to a single leaf by repeatedly removing visible duplication events, and

$$
\frac{\lvert\mathcal D_n\rvert}{(2n-3)!!}\longrightarrow0\qquad(n\to\infty),
$$

where $(2n-3)!!$ is the number of all rooted binary trees with $n$ labelled leaves. A visible duplication is a set of cherries joining two adjacent blocks of consecutive segments in the current order.

## Depends on

- [Schröder's count of rooted binary phylogenetic trees](../../../../Combinatorics/elementary-enumeration/counting-binary-phylogenetic-trees/nat-card-rooted-binary-tree.md)

## Proof depends on

- [Schröder's count of rooted binary phylogenetic trees](../../../../Combinatorics/elementary-enumeration/counting-binary-phylogenetic-trees/nat-card-rooted-binary-tree.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Tandem duplication model and duplication histories.
2. Characterization of duplication trees by recursive removal of visible duplications.
3. Comparison of the number of duplication trees with all rooted binary trees.

## Sources

- [O. Gascuel, M. D. Hendy, A. Jean-Marie and R. McLachlan, *The Combinatorics of Tandem Duplication Trees*, Systematic Biology (2003)](https://doi.org/10.1080/10635150390132821)
