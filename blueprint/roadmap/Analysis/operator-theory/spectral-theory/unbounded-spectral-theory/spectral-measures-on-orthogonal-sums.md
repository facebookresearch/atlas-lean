# Gluing spectral measures with their exact domains

For any family of self-adjoint A_i on H_i with normalized representing PVMs P_i on R,
define P(B)=direct-sum_i P_i(B) on the Hilbert direct sum. This is a normalized PVM
representing the self-adjoint exact-domain sum A=direct-sum_i A_i, with
D(A)={x:x_i∈D(A_i),sum_i||A_i x_i||^2<infinity}.

## Proof sketch

Coordinate projections give normalization, intersections and strong countable
additivity; the latter follows by finite-coordinate truncation and contraction. For x,
mu_x is the sum of the mu_(x_i), with countable nonzero support. Monotone convergence
identifies integral lambda^2 d mu_x with sum_i||A_i x_i||^2. Bounded spectral cuts act
coordinatewise, so the integral equals the operator sum on exactly this domain;
self-adjointness also follows from the real integral theorem.

## Depends on

- [Projection-valued measures on a Hilbert space](../projection-valued-measures.md)
- [Spectral integration against a projection-valued measure](../spectral-integration-against-a-pvm.md)

## Proof depends on

- [Self-adjointness of real measurable spectral integrals](unbounded-real-borel-calculus.md)
- [The spectral-integral norm identity](spectral-integral-norm-identity.md)

## Sources

- Gerald Teschl, Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators, Graduate Studies in Mathematics 99, American Mathematical Society, 2009; author online edition dated 12 February 2009 — [checked edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe.pdf), §2.5 equations(2.94)–(2.96) and Theorem 2.23; §3.1 equations(3.25)–(3.28).
