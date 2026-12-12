# Continuous spectrum below a variational counting threshold

Let $A$ be a lower-semibounded self-adjoint operator on a complex Hilbert space, with quadratic form $q$ and form domain $D(q)$. For a real threshold $\lambda$ define the variational count by

$$N_q(\lambda)=\sup\bigl\{\dim L: L\subset D(q)\text{ is finite dimensional and }q(u)<\lambda\|u\|^2\text{ for every }0\ne u\in L\bigr\}.$$

If some point $s<\lambda$ is in the continuous spectrum of $A$, then $N_q(\lambda)=+\infty$. Here a continuous spectral point is in the spectrum but is not an eigenvalue of the self-adjoint operator. This count can therefore be infinite even when there are no eigenvalues below the threshold. A continuous spectral point at the threshold itself does not meet the hypothesis.

## Depends on

- [Densely defined Hilbert operators and their adjoints](../../spectral-theory/densely-defined-hilbert-operators-and-adjoints.md): the operator equals its Hilbert adjoint on the same domain; the variational subspaces are taken in its form domain, not required to consist of eigenvectors.
- [Eigenvalue counting function](../../../partial-differential-equations/p-lya-s-conjecture-on-laplacian-eigenvalues/counting-function.md): for comparison, counting a discrete sequence below a strict cutoff only counts eigenvalues, with their multiplicities.

## Proof depends on

- [Projection-valued measures on a Hilbert space](../../spectral-theory/projection-valued-measures.md): disjoint spectral windows give orthogonal projections; the projection of a bounded window and its complementary projection split the Hilbert space.
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../spectral-theory/unbounded-self-adjoint-and-trace-class-operators.md): choose a bounded open interval $J$ containing $s$ with $\sup J<\lambda$. On the complementary spectral space the reciprocal of $t-s$ is bounded. If the range of the projection for $J$ were finite dimensional, the restricted operator would also be invertible after subtracting $s$, since $s$ is not an eigenvalue. This would put $s$ in the resolvent set. The range is thus infinite dimensional; its vectors lie in $D(A)$ and satisfy $q(u)\le(\sup J)\|u\|^2$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=374), snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §13.2.1, (13.2.1), p. 363, and Definition 13.2.1, (13.2.2), and Remark 13.2.1, p. 364. The remark states the distinction between the eigenvalue count and the variational count below continuous spectrum. The spectral-window proof is supplied independently.
