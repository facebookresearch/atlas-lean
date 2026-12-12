# Subtree sums split over the children

Let `X` be a finite rooted tree (the ancestors of
every node form a chain), `w : X → M` a function to an additive commutative monoid and `x` a
node. Then the sum of `w` over the subtree of `x`, the nodes `z` with `x ≤ z`, equals `w x` plus
the sum, over the children `y` of `x` (the nodes covering `x`, `x ⋖ y`), of the sum of `w` over
the subtree of `y`.

## Sources

- N. W. Hanson, K. M. Konwar, S. J. Hallam, "LCA*: an entropy-based measure for taxonomic assignment within assembled metagenomes", Bioinformatics 32 (2016) 3535–3542, Section 2.1 (the partition `X_x = {x} ∪ ⋃_{y ∈ Y_x} X_y` and Fig. 3).
