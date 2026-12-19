# Continuous spectrum below a variational counting threshold

For the self-adjoint Laplacian $A=-\Delta$ in the variational counting problem, write $q$ for its energy form and $D(q)$ for the space of admissible form vectors. For a real threshold $\lambda$, count the dimensions of trial subspaces by

$$N_q(\lambda)=\sup\bigl\{\dim L: L\text{ is a finite-dimensional linear subspace of }D(q)\text{ and }q(u)<\lambda\|u\|^2\text{ for every }0\ne u\in L\bigr\}.$$

If some point $s<\lambda$ is in the continuous spectrum of $A$, then $N_q(\lambda)=+\infty$. Here a continuous spectral point is in the spectrum but is not an eigenvalue of the self-adjoint operator. This count can therefore be infinite even when there are no eigenvalues below the threshold. A continuous spectral point at the threshold itself does not meet the hypothesis.

## Depends on

- [Densely defined Hilbert operators and their adjoints](../../spectral-theory/densely-defined-hilbert-operators-and-adjoints.md): the operator equals its Hilbert adjoint on the same domain; the variational subspaces are taken in its form domain, not required to consist of eigenvectors.
- [Eigenvalue counting function](../../../partial-differential-equations/p-lya-s-conjecture-on-laplacian-eigenvalues/counting-function.md): for comparison, counting a discrete sequence below a strict cutoff only counts eigenvalues, with their multiplicities.
- [Dimension of a finite-dimensional vector space](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimension.md): an infinite variational count means admissible linear subspaces of arbitrarily large finite dimension.

## Proof depends on

- [Projection-valued measures on a Hilbert space](../../spectral-theory/projection-valued-measures.md): disjoint spectral windows give orthogonal projections; the projection of a bounded window and its complementary projection split the Hilbert space.
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../spectral-theory/unbounded-self-adjoint-and-trace-class-operators.md): the spectral calculus supplies the bounded-window restriction and the inverse multiplier on its complement in the independent argument given in the description.
- [Spectral integration against a projection-valued measure](../../spectral-theory/spectral-integration-against-a-pvm.md): a bounded spectral window puts its range in the operator domain and bounds the energy there by the upper endpoint times the squared norm.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=374), snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §13.2.1, (13.2.1), p. 363, and Definition 13.2.1, (13.2.2), and Remark 13.2.1, p. 364. In this Laplacian setting the remark explicitly states that (13.2.2) is infinite when the open lower half-line contains a point of continuous spectrum, unlike the eigenvalue-only count (13.2.1). The general self-adjoint formulation and its spectral-window proof are independently verified in the description.
