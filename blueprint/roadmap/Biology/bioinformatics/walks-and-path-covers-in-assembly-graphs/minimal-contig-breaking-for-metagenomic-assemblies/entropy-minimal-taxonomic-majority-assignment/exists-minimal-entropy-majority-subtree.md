# Exists minimal Entropy majority subtree reduction

A consistent, nonempty annotation tuple on a rooted taxonomy tree admits a consistent
ancestor reduction with an `α`-majority that minimizes the absolute entropy change among
all consistent ancestor reductions having an `α`-majority. An optimum collapses all original
annotations in the subtree of its majority taxon to that taxon and leaves every annotation
outside the subtree unchanged.

Hanson et al. work on the finite NCBI taxonomy tree; here the ancestor order is any partial
order with the root below every node in which the ancestors of each node form a chain. The
subtree at `x` consists of nodes `z` with `x ≤ z`. Entropy uses natural logarithms and finite
annotation support. The bounds `1 / 2 < α ≤ 1` are the range Hanson et al. give in Section 2.1
after Definition 2; `N > 0` ensures a nonempty empirical distribution. Hanson et al. state
Proposition 1 for an arbitrary annotation tuple; this statement assumes the tuple consistent.

## Sources

- N. W. Hanson, K. M. Konwar and S. J. Hallam, "LCA*: an entropy-based measure for taxonomic assignment within assembled metagenomes", Bioinformatics 32 (2016), 3535–3542, Section 2.1, Definitions 1–3, Equation (1) and Proposition 1, https://doi.org/10.1093/bioinformatics/btw400.
