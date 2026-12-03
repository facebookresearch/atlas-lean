# Self-adjointness of real measurable spectral integrals

For a normalized PVM P on (X,Sigma) and a finite real measurable g, g(P) is a densely
defined self-adjoint operator with D(g(P))={x:integral |g|^2 d mu_x<infinity}. The
spaces P({|g|≤n})H form a core, and ||g(P)x||^2=integral |g|^2 d mu_x.

## Proof sketch

The increasing cuts make the domain dense and approximate both x and g(P)x. Symmetry
follows from bounded-cut adjoint identities. If y is in the adjoint domain with adjoint
value z, testing against P({|g|≤n})h gives g_n(P)y=P({|g|≤n})z. The norm identity and
monotone convergence imply y is in the maximal domain; the cutoff limits identify the
adjoint value. No separability enters.

## Depends on

- [Spectral integration against a projection-valued measure](../spectral-integration-against-a-pvm.md)
- [The adjoint of a partial linear map](../partial-hilbert-operators/adjoint-of-a-partial-linear-map.md)

## Proof depends on

- [The bounded measurable spectral star representation](bounded-borel-functional-calculus.md)
- [The spectral-integral norm identity](spectral-integral-norm-identity.md)
- [Strong bounded convergence in spectral calculus](spectral-bounded-convergence.md)

## Sources

- Gerald Teschl, Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators, Graduate Studies in Mathematics 99, American Mathematical Society, 2009; author online edition dated 12 February 2009 — [checked edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe.pdf), Theorem 3.2 and its adjoint-domain proof, printed p.92.
- Bruce Blackadar, Operator Algebras, Encyclopaedia of Mathematical Sciences 122, Springer, 2006; corrected author copy — [checked edition](https://bruceblackadar.com/Mathematics/Cycr.pdf), I.7.4.6–I.7.4.7(ii), printed pp.35–36.
