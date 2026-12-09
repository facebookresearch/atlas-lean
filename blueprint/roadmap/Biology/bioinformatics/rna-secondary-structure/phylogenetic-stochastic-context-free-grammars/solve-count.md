# The counting algebra returns the size of the search space

Suppose that the productions of
each nonterminal of `G` produce pairwise disjoint sets of trees (no tree is built by two of them
from derived arguments) and that `n` bounds the heights of the trees of the search space `𝒢(w)`, the
height of a tree being one more than the largest height of its subtrees. Then the yield parser at
depth `n` with the counting algebra (each function symbol the product of its answer arguments;
objective `h [] = []` and `h z = [z₁ + ⋯ + z_r]` for `z = [z₁, …, z_r] ≠ []`) returns
`[(𝒢(w)).ncard]`, the number of trees of `𝒢(w)`, when `𝒢(w)` is nonempty, and `[]` when it is empty.

## Sources

- P. Steffen and R. Giegerich, *Versatile and declarative dynamic programming using pair algebras*, BMC Bioinformatics 6 (2005), 224, discussion of `wuchty98(count, w)`, where it is stated for that grammar; proved here for every grammar whose productions produce disjoint sets of trees, at a depth that bounds the heights of the trees.
