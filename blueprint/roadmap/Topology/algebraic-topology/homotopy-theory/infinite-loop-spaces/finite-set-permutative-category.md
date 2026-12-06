# The permutative category of finite sets

Use the strict skeletal groupoid with objects $n\in\mathbb N$, endomorphism groups
$\Sigma_n$, and no maps between unequal objects. Composition is permutation
composition. Its tensor product is addition on objects and block sum on permutations,
with unit $0$; its symmetry is the block-swap permutation. It represents the symmetric
monoidal groupoid of finite sets and bijections under disjoint union.

## Construction

For $\sigma\in\Sigma_n$ and $\tau\in\Sigma_m$, the block sum acts by $\sigma$ on
the first $n$ entries and by $n+\tau(i-n)$ on the remaining $m$ entries. The block
swap sends $i<n$ to $m+i$ and $n+j$ to $j$. Evaluation on blocks gives the bifunctor,
unit, associativity and symmetry identities. The specified skeleton supplies the
strict associativity and unit convention.

## Depends on

- [Groupoids](../../../../CategoryTheory/examples-of-categories/groupoid.md)
- [Symmetric groups](../../../../GroupTheory/automorphisms/automorphism-groups/symmetric-group.md)

## Sources

- Charles Weibel, The K-book, Graduate Studies in Mathematics 145, AMS, 2013 — [checked edition](https://sites.math.rutgers.edu/~weibel/Kbook/Kbook.IV.pdf), IV Definition 4.1 and Example 4.1.1(a), the finite-set isomorphism groupoid and its permutation-group skeleton.
