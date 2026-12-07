# Collapse onto the root of a subtree

In a partial order read as a rooted tree, with
`x ≤ a` meaning that `x` is `a` or an ancestor of `a`, `collapse x a = x` if `x ≤ a` and
`collapse x a = a` otherwise: a node of the subtree rooted at `x` moves to `x`, and every other
node, an ancestor of `x` included, stays where it is.

## Sources

- N. W. Hanson, K. M. Konwar, S. J. Hallam, "LCA*: an entropy-based measure for taxonomic assignment within assembled metagenomes", Bioinformatics 32 (2016) 3535–3542, Section 2.1 (a consistent reduction as the collapsing of all annotations of the sub-tree of `x` to `x`).
