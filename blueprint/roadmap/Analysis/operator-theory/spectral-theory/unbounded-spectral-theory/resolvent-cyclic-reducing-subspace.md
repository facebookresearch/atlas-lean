# Separable cyclic reducing subspaces of a resolvent

Let A be densely defined self-adjoint and R=(A+iI)^(-1). For v∈H,
M_v=closure(span_C{R^j(R*)^k v:j,k≥0}) is separable, is invariant under both R and R*,
and reduces A: its orthogonal projection maps D(A) into itself and commutes with A on
that domain. The restriction of A to D(A)∩M_v is self-adjoint on M_v.

## Proof sketch

The generators are countable and commute, so their rational-complex span is countable
dense and both bounded resolvents preserve the closure. Invariance under an operator and
its adjoint makes M_v and its complement invariant, hence its projection commutes with
R. Since D(A)=ran(R), the identity AR=I−iR gives the domain and value commutation. Both
nonreal restricted resolvents are onto M_v, proving self-adjointness of the restriction.

## Depends on

- [Nonreal resolvents of a self-adjoint operator](self-adjoint-nonreal-resolvent.md)
- [Real and complex Hilbert spaces](../../../hilbert-spaces/hilbert-space.md)

## Sources

- Bruce Blackadar, Operator Algebras, Encyclopaedia of Mathematical Sciences 122, Springer, 2006; corrected author copy — [checked edition](https://bruceblackadar.com/Mathematics/Cycr.pdf), I.7.3.3 nonreal resolvents and I.7.4.2 reducing spectral subspaces.
- Gerald Teschl, Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators, Graduate Studies in Mathematics 99, American Mathematical Society, 2009; author online edition dated 12 February 2009 — [checked edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe.pdf), §2.5 reducing-subspace criterion, printed p.80.
