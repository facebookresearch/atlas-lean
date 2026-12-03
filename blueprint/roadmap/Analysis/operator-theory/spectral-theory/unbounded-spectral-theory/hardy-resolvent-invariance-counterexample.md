# An invariant resolvent space need not reduce the operator

Let U=M_z on complex L2(S1) with normalized Haar measure and let A=i(I+U)(I−U)^(-1) on
ran(I−U). Then A is self-adjoint and R=(A+iI)^(-1)=(I−U)/(2i). The closed span of
{R^j1:j≥0} is the Hardy subspace closure(span{z^k:k≥0}); it is R-invariant, but its
orthogonal complement is not R-invariant.

## Proof sketch

The unitary multiplication operator has no eigenvector at 1, so Cayley correspondence
gives A and R. Powers of I−U span exactly the nonnegative powers of z by the binomial
triangular identities. The negative Fourier function z^(-1) is orthogonal to that span,
while R z^(-1)=(z^(-1)−1)/(2i) has a nonzero constant component.

## Depends on

- [Cayley correspondence for self-adjoint operators](self-adjoint-cayley-transform.md)

## Sources

- Gerald Teschl, Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators, Graduate Studies in Mathematics 99, American Mathematical Society, 2009; author online edition dated 12 February 2009 — [checked edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe.pdf), Theorem 2.25 and resolvent formula in its proof, printed pp.81–82.
