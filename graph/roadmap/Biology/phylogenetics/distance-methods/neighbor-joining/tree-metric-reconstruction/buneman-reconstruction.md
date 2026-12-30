# Reconstructing a tree metric from Buneman indices

Let $X$ be finite with $|X|\ge 2$. Consider a tree metric $d$ on $X$ given by path lengths in a finite $X$-tree. Here a map from $X$ to the vertices must cover every vertex of degree at most two, but several labels may occupy one vertex. Internal edges have positive lengths and pendant edges have nonnegative lengths. Write $\beta$ for the Buneman index of $d$ and let $\mathcal S^+$ consist of the splits of positive index together with all trivial splits, those having a singleton side. Count each unordered split only once.

The reconstruction problem is to realize $\mathcal S^+$ as the exact split system of an $X$-tree, unique up to label-preserving isomorphism, and recover $d$ by assigning length $\beta(\sigma)$ to the edge for each split $\sigma$. With $\delta_\sigma$ the split metric, the target identity is

$$d(x,y)=\sum_{\sigma\in\mathcal S^+}\beta(\sigma)\,\delta_\sigma(x,y) \qquad (x,y\in X).$$

## Depends on

- [Tree metric](../../../../../GraphTheory/graph-families-and-operations/tree-metrics-and-the-four-point-condition/is-tree-metric.md)
- [Split system](../../../phylogenetic-diversity/is-split-system.md)
- [Split Metric](../../../splits-and-quartets/splits-compatibility-ultrametrics-and-upgma/split-decomposition/split-metric.md)
- [Buneman split index and split weights of a tree metric](../buneman-split-index-and-split-weights-of-a-tree.md)
- [Pairwise compatible splits determine a unique unrooted X-tree](../pairwise-compatible-splits-determine-a-unique-un.md)

## Proof depends on

- [Compatible splits](../../../splits-and-quartets/splits-compatibility-ultrametrics-and-upgma/compatible.md)
- [Split decomposition of a tree metric](../dist-eq-sum-darts.md)

## Expansion

- Identify the positive-index splits with the positive-length edges of the input tree and establish compatibility after adjoining the trivial splits.
- Describe how the two labelled trees correspond after contracting zero-length pendant edges, including labels at internal vertices and labels sharing a vertex.
- Prove the identity from the path sum, including the case of two labels and the possibility of a zero index on a trivial split.

## Sources

- S. Roch, [*Notes 1: X-trees*](https://people.math.wisc.edu/~roch/evol-gen/roch-evolgen-notes1.pdf), MATH 833, Fall 2012, Definitions 1.1, 1.3 and 1.7, pp. 1–3 (pendant and internal edges, general $X$-trees and their isomorphisms), and [*Notes 6: Tree metrics*](https://people.math.wisc.edu/~roch/evol-gen/roch-evolgen-notes6.pdf), Definition 6.1, p. 1 (path lengths).
- C. Semple and M. Steel, *Phylogenetics*, Oxford University Press (2003), split decomposition of tree metrics (not read; unverified).
