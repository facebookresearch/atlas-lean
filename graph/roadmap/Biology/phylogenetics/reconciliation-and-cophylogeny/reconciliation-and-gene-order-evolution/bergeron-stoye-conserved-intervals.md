# Bergeron-Stoye conserved intervals of sets of permutations

For a set of signed permutations, the conserved intervals, delimited by two genes that appear in the same orientation with identical content in all permutations, have a chained structure of linear size and are counted in O(kn) time, linear in the input size, giving a measure of genome similarity.

Let $\Pi$ be a set of $k\ge1$ signed permutations of $[n]$, $n\ge1$, relabelled so that one of them is the identity. For $a<b$, the interval $[a,b]$ is conserved in $\Pi$ if in every $\pi\in\Pi$ either $a$ precedes $b$ or $-b$ precedes $-a$, and the set of genes strictly between them, ignoring signs, is the same in every $\pi$. A conserved interval is irreducible if it is not a union of smaller conserved intervals; a chain is a sequence $[a_0,a_1],[a_1,a_2],\dots,[a_{r-1},a_r]$ of irreducible conserved intervals with shared endpoints.

**Theorem (Bergeron–Stoye, 2006).** Under the hypotheses above, any two irreducible conserved intervals are nested, disjoint, or share exactly one endpoint; there are fewer than $n$ of them; every conserved interval is $[a_i,a_j]$ for some maximal chain $[a_0,a_1],\dots,[a_{r-1},a_r]$; and the number $N(\Pi)$ of conserved intervals, which equals the sum of $r(r+1)/2$ over maximal chains with $r$ links, can be computed in time

$$
O(kn).
$$

The resulting interval distance between two permutations is a measure of rearrangement that can be computed in linear time.

## Depends on

- [Signed permutation of 1, …, n](../../../../Combinatorics/permutations/permutation-statistics/sorting-by-reversals/svalid.md)

## Proof depends on

- [Permutation of 1, …, n as a list of integers](../../../../Combinatorics/permutations/permutation-statistics/sorting-by-reversals/uvalid.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Definition of conserved intervals for signed permutations.
2. Structural lemmas: irreducible conserved intervals are chained or nested; linear bound.
3. Linear-time computation and behavior under reversals.

## Sources

- [A. Bergeron and J. Stoye, *On the Similarity of Sets of Permutations and Its Applications to Genome Comparison*, Journal of Computational Biology (2006)](https://doi.org/10.1089/cmb.2006.13.1340)
