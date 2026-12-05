# Feynman–Hellmann holds for analytic normalized branches at multiple eigenvalues

Let $A(z)$ be a holomorphic family of type (A) on a nonzero complex Hilbert space near a real $t_0$, self-adjoint for real $t$. Let $\lambda(z)$ and $\phi(z)$ be holomorphic in $\mathbb C$ and the fixed graph domain, respectively, with $A(z)\phi(z)=\lambda(z)\phi(z)$. For real $t$ near $t_0$, assume $\|\phi(t)\|=1$ and that $\lambda(t)$ is an isolated eigenvalue of finite multiplicity. Then $\lambda\prime(t)=\langle\phi(t),A\prime(t)\phi(t)\rangle$ for such real $t$, using the conjugate-first inner product and the graph-domain operator derivative. Multiplicity greater than one, including at a crossing, is allowed.

## Proof sketch

Differentiate the eigen-equation in H, which is legitimate because phi is graph-holomorphic and A is holomorphic as a bounded map from that graph space to H. Pair it with phi in the first argument. Self-adjointness gives ⟨phi,A phi_prime⟩=⟨A phi,phi_prime⟩=lambda ⟨phi,phi_prime⟩, since lambda is real. These terms cancel the same terms from differentiating lambda phi, leaving lambda_prime ||phi||^2=⟨phi,A_prime phi⟩. Normalization yields the result even at a crossing.

## Depends on

- [Common-domain holomorphic families of type(A)](../common-domain-holomorphic-families/holomorphic-family-type-a.md)
- [Real and complex Hilbert spaces](../../../../../hilbert-spaces/hilbert-space.md)
- [The adjoint of a partial linear map](../../../partial-hilbert-operators/adjoint-of-a-partial-linear-map.md)
- [The graph-norm domain of a linear operator](../../../../strongly-continuous-semigroups/analytic-semigroups/sectorial-resolvents/closed-operator-graph-norm.md)
- [The Riesz spectral projection on a resolvent circle](../riesz-projections-and-eigenvalue-variation/riesz-spectral-projection.md)

## Proof depends on

- [A type(A) family is holomorphic on a fixed graph-norm domain](../common-domain-holomorphic-families/type-a-graph-norm-operator-holomorphy.md)
- [Taylor coefficients and derivatives of a type(A) family are graph bounded](../common-domain-holomorphic-families/type-a-taylor-and-relative-derivative.md)

## Sources

- Tosio Kato, *Perturbation Theory for Linear Operators*, corrected printing of the second edition (1980), Classics in Mathematics reprint, Springer, 1995, ISBN 3-540-58661-X — [source edition](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/kato1.pdf), VII §3.2, p. 387 and footnote 1 (isolated finite-multiplicity branches and normalized holomorphic eigenvectors), and §3.4, equation (3.18) and footnote 1, p. 391 (the derivative formula on such a branch, including at crossings).
