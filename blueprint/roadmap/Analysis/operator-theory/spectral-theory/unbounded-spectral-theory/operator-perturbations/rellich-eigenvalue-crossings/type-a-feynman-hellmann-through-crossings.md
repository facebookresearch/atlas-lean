# Feynman–Hellmann holds for analytic normalized branches at multiple eigenvalues

Let A(z) be a self-adjoint-on-real type(A) family on a nonzero complex Hilbert space near real t0. Suppose lambda(z) and phi(z) are holomorphic into C and the fixed graph domain, with A(z)phi(z)=lambda(z)phi(z) and ||phi(t)||=1 for real t. Then lambda_prime(t)=⟨phi(t),A_prime(t)phi(t)⟩ for real t near t0, using the conjugate-first inner product and the graph-domain operator derivative. No simple-eigenvalue or rank-one spectral-cluster hypothesis is required.

## Proof sketch

Differentiate the eigen-equation in H, which is legitimate because phi is graph-holomorphic and A is holomorphic as a bounded map from that graph space to H. Pair it with phi in the first argument. Self-adjointness gives ⟨phi,A phi_prime⟩=⟨A phi,phi_prime⟩=lambda ⟨phi,phi_prime⟩, since lambda is real. These terms cancel the same terms from differentiating lambda phi, leaving lambda_prime ||phi||^2=⟨phi,A_prime phi⟩. Normalization yields the result even at a crossing.

## Depends on

- [Common-domain holomorphic families of type(A)](../common-domain-holomorphic-families/holomorphic-family-type-a.md)
- [Real and complex Hilbert spaces](../../../../../hilbert-spaces/hilbert-space.md)
- [The adjoint of a partial linear map](../../../partial-hilbert-operators/adjoint-of-a-partial-linear-map.md)

## Proof depends on

- [A type(A) family is holomorphic on a fixed graph-norm domain](../common-domain-holomorphic-families/type-a-graph-norm-operator-holomorphy.md)
- [Taylor coefficients and derivatives of a type(A) family are graph bounded](../common-domain-holomorphic-families/type-a-taylor-and-relative-derivative.md)

## Sources

- Tosio Kato, Perturbation Theory for Linear Operators, corrected second edition (1980), Classics in Mathematics reprint, Springer, 1995, ISBN 3-540-58661-X — [source edition](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/kato1.pdf), VII§3.4 equation (3.18) and its full normalized-eigenvector justification, printed p.391; II§6.3 equation (6.10) referred to there; direct graph-space differentiation removes the simple-eigenvalue restriction.
