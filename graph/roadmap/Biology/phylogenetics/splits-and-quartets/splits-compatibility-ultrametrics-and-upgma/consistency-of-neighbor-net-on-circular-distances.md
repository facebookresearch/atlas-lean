# Consistency of Neighbor-Net on circular distances

Let $X$ be a finite set with $n$ elements. A split $\{A, B\}$ is compatible with an ordering $x_1, \dots, x_n$ of $X$ if $A$ or $B$ is an interval $\{x_i, \dots, x_j\}$, and a split system is circular if all its splits are compatible with one ordering. A split weight function $\omega \ge 0$ on the splits induces the distance $d_\omega = \sum_S \omega(S)\,d_S$, where $d_S(x, y) = 1$ if $S$ separates $x$ and $y$ and $0$ otherwise; $d$ is a circular distance if $d = d_\omega$ for some $\omega$ with circular support, and this representation is unique. Bryant, Moulton and Spillner (2007, Theorem 4.1) prove that if the input to Neighbor-Net is a circular distance function $d$, its output is a circular split weight function $\omega$ with $d = d_\omega$; so Neighbor-Net recovers the splits of positive weight and their weights exactly. In particular, given an additive tree distance, it returns the splits of the edges of positive length, that is, the tree with its zero-length edges contracted; it returns the tree itself when every internal edge has positive length, since a zero-length internal edge leaves the distance unchanged. The key step (Theorem 4.2) is that the ordering procedure of Neighbor-Net returns an ordering compatible with $d$, using Theorem 4.8: on a circular distance, a pair minimizing the selection criterion $Q(x, y) = (n - 2)d(x, y) - \sum_z d(x, z) - \sum_z d(y, z)$ is adjacent in at least one ordering compatible with $d$.

## Depends on


- [Split Metric](split-decomposition/split-metric.md)
- [Compatibility of a split with an ordering](split-decomposition/split-compatible-with-ordering.md)
- [Compatibility of a distance with an ordering](split-decomposition/distance-compatible-with-ordering.md)
- [Is Circular](../tree-spaces-and-split-systems/circular-network-reconstruction-from-distorted-metrics/is-circular.md)
- [Edge splits of a tree](edge-splits.md)

## Proof depends on


- [Neighbor-joining Q-criterion](../../distance-methods/neighbor-joining/q-criterion.md)
- [The Q-criterion inequality for an ordering-compatible split](split-decomposition/split-q-criterion-inequality.md)
- [Reinsertion of a short-arc Q-minimizing pair](split-decomposition/short-arc-q-minimizer-reinsertion.md)
- [Circular split weights by non-negative least squares](../circular-split-networks/circular-split-weights-by-non-negative-least-squares.md)

## Expansion

1. Relate the fixed-order definitions to circular split systems and circular distances by existential quantification over orderings. Prove uniqueness of the nonnegative circular split representation even when the two representations use different compatible orderings.
2. Specify the Neighbor-Net ordering recursion: ordered clusters, selection of a cluster pair and its joining endpoints, merging, three-to-two reduction, and undoing the reduction. Connect the resulting ordering to the linked nonnegative least-squares weight fit over compatible splits.
3. Complete Theorem 4.8 for all distinct minimizing pairs. Lemma 4.7 and the reinsertion step cover the stated short-arc range; the proof must also handle a minimizing pair opposite on an even-sized compatible circle, for which the shorter-arc indexing gives $r=n/2+1$.
4. Establish the ordering invariant in Theorem 4.2 by induction first on the number of elements and then on the number of clusters, including compatibility in both the selection and reduction branches and after undoing a reduction. Deduce Theorem 4.1 by exhibiting a zero-residual feasible fit and applying uniqueness to recover the weights.
5. Derive the additive-tree corollary: recover the positive-length edge splits and their weights, account for contraction of zero-length edges, and show that the tree topology is recovered when every internal edge has positive length.

## Sources

- D. Bryant, V. Moulton and A. Spillner, Consistency of the Neighbor-Net algorithm, Algorithms Mol. Biol. 2 (2007), 8, Section 2 and Theorems 4.1, 4.2 and 4.8. <https://doi.org/10.1186/1748-7188-2-8>
