# A bounded type(B) eigenvalue branch extends across an interior real endpoint

Let $q_z$ be a type(a) form family on a nonzero complex Hilbert space $H$ on an open complex neighborhood of a real point $b$, and let $A(z)$ be its associated type(B) family. Assume $q_x$ is Hermitian for real $x$ near $b$ and $A(b)$ has compact resolvent. Let $\lambda$ be real analytic on a one-sided real interval ending at $b$, with $\lambda(x)\in\sigma(A(x))$ there. If $\lambda$ is bounded on a tail at $b$, it has a limit $\mu\in\sigma(A(b))$. There is a unique holomorphic germ at $b$ agreeing with $\lambda$ on a smaller one-sided tail. This germ is an eigenvalue of $A(z)$ near $b$, including for complex $z$.

## Proof sketch

Choose a bounded closed real spectral window containing the bounded tail in its interior, with endpoints outside $\sigma(A(b))$. There are only finitely many spectral points of $A(b)$ in the window. Remove pairwise disjoint small open intervals around them; the compact remainder stays in the resolvent for parameters close to $b$. Continuity confines the tail to just one of the intervals. Applying the same exclusion with smaller intervals shows that the tail converges to the corresponding point $\mu$. A resolvent circle around $\mu$ gives a finite cluster at $b$. The local Rellich eigenvalues exhaust the cluster, so on the tail $\lambda$ agrees pointwise with one of finitely many holomorphic eigenvalue functions. One agrees identically on a smaller tail: the zeros of each nonidentical analytic difference are isolated. Its germ extends $\lambda$, and the identity principle makes the extension unique. The argument works on either side of $b$.

## Depends on

- [Associated operator families of type(B)](../form-holomorphic-families/holomorphic-operator-family-type-b.md)

## Proof depends on

- [Self-adjoint representation of a closed semibounded form](../../self-adjoint-perturbation/semibounded-form-representation.md)
- [A semibounded self-adjoint operator with compact resolvent has a complete eigenspace decomposition](compact-resolvent-eigenspace-decomposition.md)
- [A compact subset of the resolvent set persists in a holomorphic family](compact-resolvent-subset-stability.md)
- [Type(B) families are holomorphic closed-operator families](../form-holomorphic-families/type-b-closed-operator-holomorphy.md)
- [The Riesz spectral projection on a resolvent circle](../riesz-projections-and-eigenvalue-variation/riesz-spectral-projection.md)
- [The Riesz projection separates the operator spectra](../riesz-projections-and-eigenvalue-variation/riesz-spectral-decomposition.md)
- [Finite type(B) spectral clusters have form-valued analytic eigenframes](type-b-form-valued-rellich-eigenpairs.md)
- [A function holomorphic on a closed disc is the sum of its Cauchy power series](../../../../../complex-analysis/cauchy-theory/cauchy-integral-theorem-and-formula/differentiable-on-has-f-power-series-on-ball.md)

## Sources

- Tosio Kato, [Perturbation Theory for Linear Operators](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/kato1.pdf), corrected second edition, Springer, 1995 reprint, VII §3.5 endpoint argument immediately before Theorem 3.9, p.392, using IV §3.1, Theorem 3.1, and the local finite-system construction in VII §§3.1–3.2, pp.385–387; the type(B) application is VII Remark 4.22, p.408.
