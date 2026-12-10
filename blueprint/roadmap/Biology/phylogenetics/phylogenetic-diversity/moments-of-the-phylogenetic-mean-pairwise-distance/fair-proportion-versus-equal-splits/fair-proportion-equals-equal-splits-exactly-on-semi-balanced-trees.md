# Fair Proportion equals Equal Splits exactly on semi-balanced trees

**Setting.** Use the Fair Proportion index $FP_T$ and the Equal Splits index $ES_T$ on a rooted binary phylogenetic tree $T$ with leaf set $[n]$, as in [Extremal gaps between the Fair Proportion and Equal Splits indices](maximal-ratios-between-the-fp-and-es-indices.md). The *fully balanced tree of height $h$*, $T^{fb}_h$, is the binary tree with $2^h$ leaves all at depth $h$. A *semi-balanced tree* is a rooted binary tree whose two maximal pending subtrees are fully balanced, $T=(T^{fb}_{h'},T^{fb}_{h''})$, with possibly different heights $h'$ and $h''$.

**Theorem.** $FP_T(i)=ES_T(i)$ for every leaf $i\in[n]$ and every assignment of positive edge lengths if and only if $T$ is semi-balanced.

In addition, on rooted trees the Fair Proportion index coincides with the Shapley value of the phylogenetic diversity game, which is the unique value satisfying Shapley's efficiency, symmetry, null-player and additivity axioms on this class of games.

## Expansion

- Prove (derived from Theorems 4 and 6, not stated in the source) that on non-semi-balanced trees Equal Splits is not a Shapley value.

## Depends on

- [Maximal ratios between the FP and ES indices](maximal-ratios-between-the-fp-and-es-indices.md)
- [Maximal FP–ES difference given the longest edge](maximal-fp-es-difference-given-the-longest-edge.md)
- [Maximal ES–FP difference given the longest edge](maximal-es-fp-difference-given-the-longest-edge.md)
- [Molecular-clock FP–ES bound given longest edge](molecular-clock-fp-es-bound-given-longest-edge.md)
- [Maximal FP–ES differences given the total length](maximal-fp-es-differences-given-the-total-length.md)

## Sources

- Kristina Wicke, Mike Steel, "Combinatorial properties of phylogenetic diversity indices", arXiv:1902.02463 (2019): Section 3, Theorem 4 (fully balanced and semi-balanced trees, characterization theorem); Section 4, Theorems 6–7 (equality of Fair Proportion with the Shapley value, after Fuchs and Jin, and uniqueness of the Shapley value for phylogenetic tree games); that Equal Splits is not a Shapley value on non-semi-balanced trees is derived from Theorems 4 and 6. <https://doi.org/10.48550/arXiv.1902.02463> Published version: Journal of Mathematical Biology 80 (2019) 687–715, <https://doi.org/10.1007/s00285-019-01438-0>.
