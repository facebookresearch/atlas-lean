# The kernel complex of a cochain-algebra map

For a cochain-algebra map $p:E\to A$, let $K^n=\ker(p:E^n\to A^n)$ in every integer degree, with the restricted differential. This is a rational cochain complex and a differential ideal of $E$, without a specified unit. If $p$ is degreewise surjective, the sequence $0\to K\to E\to A\to 0$ is short exact as a sequence of cochain complexes.

## Proof sketch

The equation $pd=dp$ makes the differential preserve the kernels and its square zero. Multiplication by any homogeneous element of $E$ preserves the kernel because $p$ is multiplicative. Inclusion followed by $p$ is zero, its image is exactly the degreewise kernel, and the surjectivity hypothesis gives exactness at the last term. These are the degreewise short-exact data for the underlying rational complexes.

## Depends on

- [Integer-graded commutative cochain algebras](../algebra-and-generators/integer-graded-commutative-cochain-algebra.md)
- [Maps of commutative cochain algebras](../algebra-and-generators/commutative-cochain-algebra-map.md)
- [Cochain complexes](../../../../../../CategoryTheory/homological-algebra/complexes-and-homology/cochain-complex.md)

## Sources

- Dennis Sullivan, Infinitesimal computations in topology, Publications Mathématiques de l’IHÉS 47 (1977), 269–331 — [source edition](https://www.numdam.org/item/PMIHES_1977__47__269_0.pdf), §3, Proposition 3.5 pp284–285, relative cochain obstructions; generic cochain kernel presentation used by the source lifting argument.
