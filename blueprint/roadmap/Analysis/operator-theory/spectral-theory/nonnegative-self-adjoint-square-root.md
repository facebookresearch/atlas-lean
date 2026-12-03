# The nonnegative self-adjoint square root

Every nonnegative densely defined self-adjoint A on an arbitrary complex Hilbert space has a unique nonnegative self-adjoint B with B^2=A as operators, including equality of domains. If P_A is its representing PVM, B=integral sqrt(max(lambda,0)) dP_A and D(B)={x:integral lambda d mu_x<infinity}.

## Proof sketch

A negative bounded spectral cut would contradict nonnegativity, so P_A is supported $on[0,infinity)$. The real integral theorem defines B, and the norm identity/cut approximation identifies D(B²) with the lambda²-integrable domain of A. For uniqueness take the PVM of any nonnegative self-adjoint candidate B; pushing it forward under t↦t² gives a representing PVM of A. The square map is injective $on[0,infinity)$, so unique spectral resolution recovers B.

## Depends on

- [Arbitrary-Hilbert self-adjoint spectral resolution](unbounded-self-adjoint-spectral-resolution.md)
- [Self-adjointness of real measurable spectral integrals](unbounded-real-borel-calculus.md)

## Proof depends on

- [The spectral-integral norm identity](spectral-integral-norm-identity.md)
- [Exact domains of products of real spectral integrals](spectral-integral-product-domain.md)

## Sources

- Bruce Blackadar, Operator Algebras, Encyclopaedia of Mathematical Sciences 122, Springer, 2006; corrected author copy — [source edition](https://bruceblackadar.com/Mathematics/Cycr.pdf), I.7.3.7 and I.7.4.7(ii),(iv), positive square-root functional-calculus specialization.
- Gerald Teschl, Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators, Graduate Studies in Mathematics99, American Mathematical Society,2009; author online edition dated12 February2009 — [source edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe.pdf), Theorem3.2 and form-domain formula(3.51), printed pp.92–97.

- Bruce Blackadar, Operator Algebras, Encyclopaedia of Mathematical Sciences 122, Springer, 2006; corrected author copy — [checked edition](https://bruceblackadar.com/Mathematics/Cycr.pdf), I.7.3.7 and I.7.4.7(ii),(iv), positive square-root functional-calculus specialization.
- Gerald Teschl, Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators, Graduate Studies in Mathematics99, American Mathematical Society,2009; author online edition dated12 February2009 — [checked edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe.pdf), Theorem3.2 and form-domain formula(3.51), printed pp.92–97.
