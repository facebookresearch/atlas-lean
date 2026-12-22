# Ajtai–Komlós–Szemerédi (AKS) theorem: explicit O(log n)-depth sorting networks

Sorting $n$ keys by a fixed data-oblivious comparator network can be accomplished in optimal depth $O(\log n)$ and total size $O(n \log n)$, matching the comparison-sorting lower bound.

**Theorem (Ajtai, Komlós, and Szemerédi, 1983).** For every integer $n \ge 2$, there exists an explicit comparator sorting network on $n$ wires with depth

$$
O(\log n)
$$

and total number of comparators $O(n \log n)$ that sorts every input sequence $(x_1, \dots, x_n)$ from any linearly ordered set.

## Depends on

- [Comparator network](sorting-networks-and-the-zero-one-principle/network.md)

## Proof depends on

- [The 0-1 principle](sorting-networks-and-the-zero-one-principle/sorts-of-sorts-bool.md)
- [Zig-zag tower expanders on every vertex count by contraction](../../../GraphTheory/graph-families-and-operations/expansion-and-mixing/explicit-and-random-expander-constructions/zig-zag-expanders-on-every-vertex-count.md)

## Expansion

Formalize $\varepsilon$-halvers (constant-depth comparator networks built from explicit bounded-degree bipartite expander graphs, e.g. via [explicit zig-zag expanders](../../../GraphTheory/graph-families-and-operations/expansion-and-mixing/explicit-and-random-expander-constructions/zig-zag-expanders-on-every-vertex-count.md), such that for every $0$–$1$ input with $k \le n/2$ ones, at most $\varepsilon k$ ones remain in the first half) and $\varepsilon$-near-sorters. Using the Zero-One Principle ([the 0-1 sorting principle](sorting-networks-and-the-zero-one-principle/sorts-of-sorts-bool.md)), build the AKS / Paterson separator-tree sorting network: maintain items in bags at nodes of a complete binary tree of height $\lceil \log_2 n \rceil$, apply constant-depth $\varepsilon$-nearsort splitters at every bag in each round to push misplaced items toward their target leaves (sending strays up to parent bags and correctly routed items down to children), and prove the geometric strangeness-decay invariant showing that after $O(\log n)$ rounds every item reaches its sorted leaf.

## Sources

- M. Ajtai, J. Komlós, and E. Szemerédi, "An $O(n \log n)$ sorting network", *Proceedings of the 15th Annual ACM Symposium on Theory of Computing (STOC 1983)*, 1–9.
- M. S. Paterson, "Improved sorting networks with $O(\log N)$ depth", *Algorithmica* 5(1–4) (1990), 75–92.
