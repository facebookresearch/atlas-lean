# Cayley correspondence for self-adjoint operators

On an arbitrary complex Hilbert space, A↦U=(A−iI)(A+iI)^(-1) is a bijection between
densely defined self-adjoint operators and unitaries U with ker(I−U)=0. Its inverse has
domain ran(I−U) and value A=i(I+U)(I−U)^(-1); moreover (A+iI)^(-1)=(I−U)/(2i).

## Proof sketch

The resolvent identities and ||(A−i)x||=||(A+i)x|| make U unitary. Conversely ker(I−U)=0
also gives dense range because U is unitary. The displayed inverse is symmetric and both
A±i are onto, so it is self-adjoint; the algebraic identities prove that the
constructions are inverse. This is the inverse of Blackadar’s Cayley convention and
exactly Teschl’s convention.

## Depends on

- [The adjoint of a partial linear map](../partial-hilbert-operators/adjoint-of-a-partial-linear-map.md)
- [Bounded linear operators between normed spaces](../../bounded-operators/norms-and-operator-topologies/bounded-linear-operator.md)

## Proof depends on

- [Nonreal resolvents of a self-adjoint operator](self-adjoint-nonreal-resolvent.md)
- [The two-range self-adjointness criterion](symmetric-two-resolvent-criterion.md)

## Sources

- Gerald Teschl, Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators, Graduate Studies in Mathematics 99, American Mathematical Society, 2009; author online edition dated 12 February 2009 — [checked edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe.pdf), Theorem 2.25, its proof and the self-adjoint/unitary consequence, printed pp.81–82.
- Bruce Blackadar, Operator Algebras, Encyclopaedia of Mathematical Sciences 122, Springer, 2006; corrected author copy — [checked edition](https://bruceblackadar.com/Mathematics/Cycr.pdf), I.7.4.1–I.7.4.2, printed p.34, with c(A)=U*.
