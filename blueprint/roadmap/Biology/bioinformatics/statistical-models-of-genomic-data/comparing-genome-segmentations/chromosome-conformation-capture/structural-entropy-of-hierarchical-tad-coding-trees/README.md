# Structural entropy of hierarchical TAD coding trees

Hierarchical topologically associated domains (TADs) inferred from a Hi-C contact matrix by viewing it as a weighted graph on genomic bins and choosing a tree of nested intervals of consecutive bins (a coding tree) of minimum structural entropy. Refinement and binarization never increase the entropy, so optimal trees are found by interval dynamic programming once the number of leaves (or the height) is fixed.

- [Recurrence for optimal binary coding trees](recurrence-for-optimal-binary-coding-trees.md)
- [Optimal k-leaf coding trees in O(k^2 n^3) time](optimal-k-leaf-coding-trees-in-o-k-2-n-3-time.md)
- [Height-bounded optimal coding trees](height-bounded-optimal-coding-trees.md)
