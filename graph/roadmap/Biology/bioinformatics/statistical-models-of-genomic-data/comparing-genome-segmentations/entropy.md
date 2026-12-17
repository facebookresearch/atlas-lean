# Structural entropy of a coding tree

For a tree placed at `a`, `entropy X a T` is the
sum of `nodeEntropy X U P` over its non-root nodes, with `U` the bins of the node and `P` those
of its parent, plus the sum of `nodeEntropy X {i} L` over its bins `i`, with `L` the bins of the
leaf holding `i`; this is Eq. (3), the root contributing `0`. Recursively,
`entropy X a (leaf w)` is the sum of `nodeEntropy X {i} (bins n a (a + w))` over
`i ∈ bins n a (a + w)`, and `entropy X a (node cs)` is
`entropyList X (bins n a (a + widthList cs)) a cs`.

## Sources

- Y. W. Zhang, M. B. Wang, S. C. Li, "SuperTAD: robust detection of hierarchical topologically associated domains with optimized structural information", Genome Biology 22:45 (2021), Methods, Eq. (3).
