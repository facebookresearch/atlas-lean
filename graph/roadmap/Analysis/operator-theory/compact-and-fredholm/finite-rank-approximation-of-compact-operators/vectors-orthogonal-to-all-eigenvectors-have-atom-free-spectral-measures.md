# For a self-adjoint operator, a vector orthogonal to every eigenvector has a scalar spectral measure without atoms

Let $A$ be a self-adjoint operator, possibly unbounded, on a separable complex Hilbert space $H$, with inner product linear in the second entry. Let $P_A$ be its projection-valued measure and, for $u\in H$, $\mu_u(B)=\|P_A(B)u\|^2$ the scalar spectral measure of $u$ on Borel $B\subseteq\mathbb R$. For an eigenvalue $\lambda$ of $A$ write $P_\lambda=P_A(\{\lambda\})$.

**Lemma.** For every real $\lambda$, the range of $P_A(\{\lambda\})$ is the eigenspace $\ker(A-\lambda)$, which is $\{0\}$ when $\lambda$ is not an eigenvalue. Consequently, if $v\in H$ is orthogonal to every eigenvector of $A$, then $\mu_v(\{\lambda\})=0$ for every real $\lambda$, and $P_\lambda v=0$ for every eigenvalue $\lambda$.

## Depends on

- [Projection-valued measures on a Hilbert space](../../spectral-theory/spectral-measures-and-integrals/projection-valued-measures.md)
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md), for $A$ as a spectral integral of its projection-valued measure.

## Proof depends on

- [Projection-valued measures on a Hilbert space](../../spectral-theory/spectral-measures-and-integrals/projection-valued-measures.md), for orthogonality and multiplicativity of the projections $P_A(B)$.
- [Spectral integration against a projection-valued measure](../../spectral-theory/spectral-measures-and-integrals/spectral-integration-against-a-pvm.md), for the domain of an unbounded spectral integral and its norm identity.

## Expansion

- Formalize the lemma.

## Sources

- Derived here.
