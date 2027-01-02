# Structural entropy of hierarchical TAD coding trees

To infer hierarchical topologically associated domains (TADs) from a [Hi-C matrix](../../is-hi-cmatrix.md) on [consecutive bins](../../bins.md), one seeks a [coding tree](../../coding-tree.md) of minimum [structural entropy](../../entropy.md). The [node and bin contributions](../../node-entropy.md) use [volume](../../vol.md), [cut](../../cut.md) and [total contact weight](../../total-weight.md).

- **Refinement.** See [cut and volume under partition](../../cut-le-sum-and-sum-vol-eq.md), the [entropy change at a leaf split](../../entropy-leaf-sub-entropy-split.md), [refinement by one leaf](../../exists-refinement.md) and [monotonicity of the minimum in the leaf count](../../min-entropy-coding-trees-succ-le.md).
- **Binarization.** See the [entropy change under grouping](../../entropy-node-sub-entropy-binarized.md), [binary replacement](../../exists-binary-le.md) and binary optima [with a fixed leaf count](../../exists-binary-is-optimal-coding-trees.md) or [without a leaf constraint](../../exists-binary-is-optimal-all-trees.md).
- **Fixed leaf count.** See the [binary and general minima](../../min-entropy-coding-trees-eq.md), the [binary interval recurrence](../../is-least-min-entropy-binary-trees.md) and [tree construction at a minimizing split](../../is-optimal-node.md).
- **Bounded height.** See the [one-leaf case](../../min-entropy-height-trees-one.md), the [case of two or more leaves](../../min-entropy-height-trees-succ.md), the [interval recurrence for sibling lists](../../is-least-min-forest-entropy.md) and the [minimum over feasible leaf counts](../../is-least-min-entropy-height-trees-at-mos.md).

- [Running times for optimal coding trees](running-times-for-optimal-coding-trees.md)

## Sources

- Y. W. Zhang, M. B. Wang, S. C. Li, "SuperTAD: robust detection of hierarchical topologically associated domains with optimized structural information", Genome Biology 22:45 (2021), Methods, Eqs (1)–(6), Lemmas 1–3 and Theorems 1–2, <https://doi.org/10.1186/s13059-020-02234-6>, PMCID PMC7831269.
