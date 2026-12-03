# Arbitrary-Hilbert self-adjoint spectral resolution

For a densely defined self-adjoint A on an arbitrary complex Hilbert space there is a
unique normalized PVM P on R such that D(A)={x:integral lambda^2 d mu_x<infinity} and
Ax=integral lambda dP(lambda)x on that domain. No separability or nonzero-space
hypothesis is imposed.

## Proof sketch

Take the bounded-normal PVM of U=(A−i)(A+i)^(-1). Its mass at 1 is zero because
ker(I−U)=0. Pull the PVM back by the homeomorphism lambda↦(lambda−i)/(lambda+i). The
inverse Cayley function is real, so its maximal spectral integral is self-adjoint and
has the same Cayley transform, proving equality with A including the domain. Conversely
a representing PVM recovers U by bounded calculus; uniqueness of its bounded-normal PVM
gives uniqueness of P.

## Depends on

- [Projection-valued measures on a Hilbert space](../projection-valued-measures.md)
- [The adjoint of a partial linear map](../partial-hilbert-operators/adjoint-of-a-partial-linear-map.md)
- [Spectral integration against a projection-valued measure](../spectral-integration-against-a-pvm.md)

## Proof depends on

- [Cayley correspondence for self-adjoint operators](self-adjoint-cayley-transform.md)
- [Projection resolution of a bounded normal operator](bounded-normal-projection-resolution.md)
- [Self-adjointness of real measurable spectral integrals](unbounded-real-borel-calculus.md)
- [The bounded measurable spectral star representation](bounded-borel-functional-calculus.md)

## Sources

- Bruce Blackadar, Operator Algebras, Encyclopaedia of Mathematical Sciences 122, Springer, 2006; corrected author copy — [checked edition](https://bruceblackadar.com/Mathematics/Cycr.pdf), I.7.4.1–I.7.4.5, full Cayley spectral-projection/core route, printed pp.34–35.
- Gerald Teschl, Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators, Graduate Studies in Mathematics 99, American Mathematical Society, 2009; author online edition dated 12 February 2009 — [checked edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe.pdf), Theorem 3.7, maximal domain(3.25), printed pp.91–97.
