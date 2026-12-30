# Determining a quartic Galois group from its cubic resolvent

Let $f\in F[X]$ be a monic irreducible separable quartic. Let $M$ be the splitting field of its pairing resolvent inside a splitting field of $f$, and write $m=[M:F]$. Up to conjugacy in the permutation group on the four roots, the Galois group of $f$ is determined as follows:

| Resolvent splitting degree | Galois group of the quartic |
| --- | --- |
| $m=1$ | The Klein four-group of double transpositions and the identity |
| $m=2$ and $f$ remains irreducible over $M$ | The dihedral group of order eight |
| $m=2$ and $f$ becomes reducible over $M$ | A cyclic group of order four |
| $m=3$ | The alternating group $A_4$ |
| $m=6$ | The symmetric group $S_4$ |

These are all the possibilities.

## Depends on

- [Field](../../../../../Algebra/rings-and-fields/field.md)
- [Polynomials in one variable over a semiring](../../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Every polynomial over a field has a splitting field](../../../../extensions-and-closure/normal-extensions-and-splitting-fields/splitting-field-existence.md)
- [Separable extension](../../../../extensions-and-closure/separable-and-purely-inseparable-extensions/separable-extension.md)
- [Galois group of a polynomial](galois-group-of-a-polynomial.md)
- [The cubic resolvent from the three pairings of four roots](pairing-resolvent.md)
- [Symmetric group: the group of permutations of a set](../../../../../GroupTheory/automorphisms/automorphism-groups/symmetric-group.md)
- [Alternating group on a finite set](../../../../../GroupTheory/permutation-groups/symmetric-groups/alternating-group.md)
- [Dihedral group](../../../../../GroupTheory/group-basics/products-and-standard-examples/dihedral-group.md)
- [Cyclic group](../../../../../GroupTheory/group-basics/cyclic-groups/cyclic-group.md)

## Proof depends on

- [The roots of an irreducible polynomial form one Galois orbit](transitivity-on-roots.md)
- [The splitting field of the resolvent as a fixed field](the-resolvent-fixed-field.md)
- [The order-reversing Galois correspondence](../../galois-correspondence-and-fixed-fields/finite-galois-correspondence.md)
- [Transitive subgroups of the symmetric group on four letters](transitive-subgroups-of-s4.md)
- [A separable polynomial whose roots form one Galois orbit is irreducible](irreducibility-from-transitivity-on-roots.md)
- [Transitive action](../../../../../GroupTheory/permutation-groups/group-actions/transitive-action.md)

## Expansion

A good expansion first compares the table and the test in degree two with the pages of the lecture notes cited below. The transitive subgroups on four letters and the criterion for irreducibility have their own pages. It remains to state separately:

- the Galois group of $f$ over $M$, as a group of permutations of the four roots;
- the case $m=2$, where irreducibility over $M$ distinguishes the dihedral group from the cyclic one.

## Sources

- The result is derived here from the pages listed under Proof depends on.
- J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), v5.10 (September 2022), Chapter 4, pp. 50–51, the table for an irreducible separable quartic and the degree-two test immediately following the table (not read; unverified).
