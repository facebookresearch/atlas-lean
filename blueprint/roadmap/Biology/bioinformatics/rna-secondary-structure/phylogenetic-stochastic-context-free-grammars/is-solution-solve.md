# The yield parser solves ADP problems that satisfy Bellman's principle

Suppose that the
productions of each nonterminal of `G` produce pairwise disjoint sets of trees (no tree is built by
two of them from derived arguments), that `alg` satisfies Bellman's principle, and that `n` bounds
the heights of the trees of the search space `𝒢(w)`, the height of a tree being one more than the
largest height of its subtrees. Then `G.solve alg n G.start w` solves the instance `w`: it is
`h [ε(t₁), …, ε(t_r)]` for the trees `t₁, …, t_r` of `𝒢(w)`, each listed once, in the order of the
candidate list. For a productive grammar, in which each subtree at the root of a derived tree has a
shorter yield than the tree, `n = |w| + 1` bounds these heights.

## Sources

- P. Steffen and R. Giegerich, *Versatile and declarative dynamic programming using pair algebras*, BMC Bioinformatics 6 (2005), 224, paragraph after Definition 2, where it is stated without proof; proved here.
