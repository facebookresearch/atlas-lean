# A semibounded self-adjoint operator with compact resolvent has a complete eigenspace decomposition

Let $T$ be a densely defined self-adjoint operator on a nonzero complex Hilbert space $H$, with spectrum bounded below. Suppose $(T-\zeta I)^{-1}$ is compact for some $\zeta\in\rho(T)$. Every point of $\sigma(T)$ is an isolated eigenvalue of finite multiplicity, and there is no finite accumulation point of $\sigma(T)$. The eigenspaces are pairwise orthogonal and their closed linear span is $H$. In particular, choosing an orthonormal basis of each eigenspace gives an orthonormal basis of $H$, indexed by a finite or countably infinite set.

## Proof sketch

Choose real $a<\inf\sigma(T)$. The resolvent identity makes $K=(T-aI)^{-1}$ compact; it is bounded self-adjoint, injective, and has dense range $D(T)$. The factorization $(T-\lambda I)K=I-(\lambda-a)K$ identifies spectral points and eigenspaces of $T$ with the nonzero spectral points and corresponding eigenspaces of $K$ under $\mu=(\lambda-a)^{-1}$. The compact-operator Fredholm alternative gives finite multiplicity, and finiteness of the eigenvalues of $K$ away from zero gives local finiteness for $T$. The compact self-adjoint range decomposition for $K$ gives orthogonality and completeness because its kernel is zero.

## Depends on

- [The adjoint of a partial linear map](../../../partial-hilbert-operators/adjoint-of-a-partial-linear-map.md)
- [Resolvents of closed Banach-space operators](../../../../strongly-continuous-semigroups/analytic-semigroups/sectorial-resolvents/closed-banach-operator-resolvent.md)

## Proof depends on

- [The first resolvent identity for a closed operator](../../../../strongly-continuous-semigroups/analytic-semigroups/sectorial-resolvents/first-closed-operator-resolvent-identity.md)
- [Fredholm alternative, Riesz–Schauder form](../../../../compact-and-fredholm/riesz-schauder-theory/fredholm-alternative.md)
- [Finiteness of large eigenvalues of a compact self-adjoint operator](../../../spectral-theorem-for-compact-self-adjoint-operat/finite-eigenvalues-of-ge.md)
- [Spectral theorem for compact self-adjoint operators (range decomposition form)](../../../spectral-theorem-for-compact-self-adjoint-operat/spectral-theorem-range-decomposition.md)

## Sources

- Tosio Kato, [Perturbation Theory for Linear Operators](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/kato1.pdf), corrected second edition, Springer, 1995 reprint, III §6.8, Theorem 6.29, p.187; V §3.8, Problem 3.27 and (3.32)–(3.33), p.277, for completeness via the compact resolvent.
