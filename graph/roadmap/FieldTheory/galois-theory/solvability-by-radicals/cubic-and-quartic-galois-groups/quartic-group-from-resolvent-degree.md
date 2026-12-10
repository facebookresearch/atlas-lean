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

- [Field](../../../../Algebra/rings-and-fields/field.md)
- [Polynomials in one variable over a semiring](../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Every polynomial over a field has a splitting field](../../../extensions-and-closure/splitting-field-existence.md)
- [Separable extension](../../../extensions-and-closure/separable-extension.md)
- [Galois group of a polynomial](galois-group-of-a-polynomial.md)
- [The cubic resolvent from the three pairings of four roots](pairing-resolvent.md)
- [Field theory reading route](../../../extensions-and-closure/field-theory-reading-route.md)
- [Symmetric and alternating groups](../../../../GroupTheory/permutation-groups/symmetric-groups/README.md)
- [Alternating group on a finite set](../../../../GroupTheory/permutation-groups/symmetric-groups/alternating-group.md)
- [Direct products and standard examples](../../../../GroupTheory/group-basics/products-and-standard-examples/README.md)
- [Dihedral group](../../../../GroupTheory/group-basics/products-and-standard-examples/dihedral-group.md)
- [Cyclic group](../../../../GroupTheory/group-basics/cyclic-groups/cyclic-group.md)

## Proof depends on

- [The roots of an irreducible polynomial form one Galois orbit](transitivity-on-roots.md)
- [The splitting field of the resolvent as a fixed field](the-resolvent-fixed-field.md)
- [Transitive action](../../../../GroupTheory/permutation-groups/group-actions/transitive-action.md)
- [Field theory reading route](../../../extensions-and-closure/field-theory-reading-route.md)

## Expansion

The proof uses the transitive subgroups on four letters and their intersections with the normal Klein four-group, together with the criterion that a transitive root action forces a separable quartic to be irreducible (Milne, p. 51 and Proposition 4.5, p. 49).

## Related results

- [The order-reversing Galois correspondence](https://github.com/facebookresearch/atlas-lean/blob/4e8d884b29d6df2ee5a1aa4102bc4f6e56eb01b2/graph/roadmap/FieldTheory/galois-theory/galois-correspondence-and-fixed-fields/finite-galois-correspondence.md)

## Sources

- J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), v5.10 (September 2022), Chapter 4, pp. 50–51, the table for an irreducible separable quartic and the degree-two test immediately following the table.
