# Stone’s unitary-group theorem

For a strongly continuous one-parameter unitary group U_t on an arbitrary complex Hilbert space, there is a unique densely defined self-adjoint A such that U_t=exp(itA). The derivative limit exists exactly on D(A) and equals iAx there.

## Proof sketch

The spectral exponential is a strongly continuous unitary group by dominated convergence, and difference quotients on D(A) converge to iA. Conversely time averages integral_0^tau U_t x dt give a dense derivative domain. Write the raw derivative generator as G; then A0=G/i is symmetric; a nonreal adjoint eigenvector would produce an exponentially growing matrix coefficient bounded by unitarity, so A0 is essentially self-adjoint. Its self-adjoint closure is A. Compare the group with its spectral exponential on the dense generator domain using the conserved squared norm; the maximal derivative domain then equals the self-adjoint domain. Replace Teschl’s generator by its negative to use exp(+itA). The proof needs no Hilbert basis.

## Depends on

- [Real and complex Hilbert spaces](../../hilbert-spaces/hilbert-space.md)
- [Adjoint of a bounded operator between Hilbert spaces](../bounded-operators/hilbert-adjoint-operator.md)

## Proof depends on

- [Arbitrary-Hilbert self-adjoint spectral resolution](unbounded-self-adjoint-spectral-resolution.md)
- [The spectral-integral norm identity](spectral-integral-norm-identity.md)
- [Strong bounded convergence in spectral calculus](spectral-bounded-convergence.md)
- [Nonreal resolvents of a self-adjoint operator](self-adjoint-nonreal-resolvent.md)

## Sources

- Gerald Teschl, Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators, Graduate Studies in Mathematics99, American Mathematical Society,2009; author online edition dated12 February2009 — [source edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe.pdf), Theorems5.1 and5.2 and full proof, printed pp.123–125; source convention U_t=exp(−itA) explicitly translated.

- Gerald Teschl, Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators, Graduate Studies in Mathematics99, American Mathematical Society,2009; author online edition dated12 February2009 — [checked edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe.pdf), Theorems5.1 and5.2 and full proof, printed pp.123–125; source convention U_t=exp(−itA) explicitly translated.
