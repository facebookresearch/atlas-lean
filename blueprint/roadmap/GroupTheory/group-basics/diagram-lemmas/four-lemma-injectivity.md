# Injectivity in a diagram of exact groups

In a commutative diagram A→B→C→D of exact group rows, if the vertical map at A is onto and those at B and D are injective, then the vertical map at C is injective. All arrows between groups are homomorphisms; the groups need not be abelian.

## Proof sketch

A kernel element in C has image zero in D and so comes from B. Its image in the lower B comes from A; lift this A element and subtract its B image. Injectivity at B makes the resulting B element zero, hence the original C element is zero.

## Depends on

- [Exactness for pointed sets](../../../CategoryTheory/examples-of-categories/pointed-sets/exact-sequence-of-pointed-sets.md)

## Sources

- Allen Hatcher, Algebraic Topology, Cambridge University Press, 2002 — [source edition](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), §2.1 five-lemma diagram chase; Theorem 4.23 proof, p. 363, nonabelian group variant.
