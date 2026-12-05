# The two-range self-adjointness criterion

A densely defined symmetric operator A on a complex Hilbert space is self-adjoint if and
only if both A−i c I and A+i c I are onto H for some c>0.

## Proof sketch

The forward implication is the nonreal resolvent theorem. Conversely the symmetric lower
bounds and surjectivity make the inverses bounded and A closed. For y∈D(A*), solve (A−i
c)x=(A*−i c)y; then y−x is in ker(A*−i c), which is the orthogonal complement of ran(A+i
c)=H. Thus y=x∈D(A), giving equality of adjoint domains.

## Depends on

- [The adjoint of a partial linear map](../partial-hilbert-operators/adjoint-of-a-partial-linear-map.md)

## Proof depends on

- [Nonreal resolvents of a self-adjoint operator](self-adjoint-nonreal-resolvent.md)

## Sources

- Gerald Teschl, Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators, Graduate Studies in Mathematics 99, American Mathematical Society, 2009; author online edition dated 12 February 2009 — [checked edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe.pdf), Lemma 2.7, both adjoint kernels/ranges in its proof, and Theorem 2.18.
