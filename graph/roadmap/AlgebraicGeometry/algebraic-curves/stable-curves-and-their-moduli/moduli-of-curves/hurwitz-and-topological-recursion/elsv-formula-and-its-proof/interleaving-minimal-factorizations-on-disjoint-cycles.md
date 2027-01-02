# Interleaving minimal factorizations on disjoint cycles

Fix a permutation $\sigma$ of $d\ge1$ letters. List its disjoint cycles, including fixed points, as $\sigma_1,\ldots,\sigma_n$ with lengths $\mu_1,\ldots,\mu_n$. Put $k=d-n$. By [Cayley's formula for transposition word length](../../../../../../GroupTheory/permutation-groups/symmetric-group-cayley-capstone/cayley-distance-equals-n-minus-cycles.md), no product of fewer than $k$ transpositions equals $\sigma$. Its ordered factorizations of length $k$ are in bijection with the following data:

1. Pairwise disjoint subsets $I_i$ of the positions $1,\ldots,k$ whose union is the full set of positions, indexed by the actual cycles, with $|I_i|=\mu_i-1$ (empty for a fixed letter).
2. For each $i$, a factorization of $\sigma_i$ on its own support into $\mu_i-1$ transpositions, to be placed in the increasing order of $I_i$.

Thus the number of such factorizations is

$$
\frac{k!}{\prod_i(\mu_i-1)!}\prod_{i:\mu_i>1}\mu_i^{\mu_i-2}.
$$

## Depends on

- A [transposition](../../../../../../GroupTheory/permutation-groups/symmetric-groups/cycles-and-transpositions/transposition.md) exchanges two letters and fixes the others. Write products in the displayed order, with the rightmost factor acting first.
- Use the [full cycle type](../../../../../../GroupTheory/permutation-groups/symmetric-groups/permutation-cycle-type.md), including a singleton orbit for each fixed letter. No transitivity condition is placed on the whole tuple.

## Proof depends on

- [Cayley's formula for transposition word length](../../../../../../GroupTheory/permutation-groups/symmetric-group-cayley-capstone/cayley-distance-equals-n-minus-cycles.md), for the lower bound $d-n$.
- [Ordered transpositions for a fixed cycle](ordered-transpositions-for-a-fixed-cycle.md)
- [Cut and join for multiplication by a transposition](../goulden-jackson-cut-and-join-equation.md), for the change in the cycle decomposition.
- [Disjoint cycle decomposition](../../../../../../GroupTheory/permutation-groups/symmetric-groups/cycles-and-transpositions/disjoint-cycle-decomposition.md), for commutation of transpositions on disjoint supports. Adjoin the fixed letters as singleton orbits here.
- [Words of given content are counted by the multinomial coefficient](../../../../../../Combinatorics/combinatorics-on-words/finite-words/lyndon-and-primitive-words/card-words-of-content-eq-multinomial.md), applied to the word of cycle indices with multiplicities $\mu_i-1$.

## Expansion

Check that the cycles rather than just their lengths are fixed in the monodromy problem. Starting with the identity, equality in the lower bound forces a join at every step. Thus each intermediate cycle is contained in a final one. Restrict to each final support and count the joins there. Reversing this restriction by interleaving gives the inverse bijection.

## Sources

- T. Graber and R. Vakil, *Hodge integrals and Hurwitz numbers via virtual localization*, Compositio Mathematica 135 (2003), DOI 10.1023/A:1021791611677, for the multiplicity problem. The positions are indexed by distinct simple branch values.
