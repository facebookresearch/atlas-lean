# Continuous spectrum below a variational counting threshold

Let $A$ be a self-adjoint operator on a separable complex Hilbert space $H$, with form domain $Q(A)$ and quadratic form $q_A$ given by its spectral measure. For a real threshold $\lambda$, count the dimensions of trial subspaces by

$$N(\lambda)=\sup\bigl\{\dim L: L\text{ is a finite-dimensional linear subspace of }Q(A)\text{ and }q_A(u)<\lambda\|u\|^2\text{ for every }0\ne u\in L\bigr\}.$$

If some point $s<\lambda$ is in the spectrum of $A$ but is not an eigenvalue of $A$, then $N(\lambda)=+\infty$. A spectral point at the threshold itself, $s=\lambda$, does not meet the hypothesis.

## Remarks

The source's claims beyond the statement above. Ivrii’s Remark 13.2.1 (p. 364) distinguishes the eigenvalue count from the variational count, which can be infinite when the lower half-line meets continuous spectrum. For the bounded smooth-domain Laplacians in Theorem 13.1.4(i) (pp. 360–361), the spectrum is discrete, so the two counts agree (Remark 13.2.1, p. 364).

## Depends on

- [Separable space](../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md)
- [Hilbert space](../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Densely defined Hilbert operators and their adjoints](../../spectral-theory/densely-defined-hilbert-operators-and-adjoints.md): the operator equals its Hilbert adjoint on the same domain; the trial subspaces are taken in its form domain, not required to consist of eigenvectors.
- [Spectrum and eigenvalues of a closed operator](spectrum-and-eigenvalues-of-a-closed-operator.md)
- [Spectral form domain and quadratic form of a self-adjoint operator](spectral-form-domain-of-a-self-adjoint-operator.md): the form domain $Q(A)$ and the form $q_A$.
- [Dimension of a finite-dimensional vector space](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimension.md): an infinite count means admissible linear subspaces of arbitrarily large finite dimension.

## Proof depends on

- [Projection-valued measures on a Hilbert space](../../spectral-theory/spectral-measures-and-integrals/projection-valued-measures.md): disjoint spectral windows give orthogonal projections.
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md): since $s$ is in the spectrum but is not an eigenvalue, it is not an isolated eigenvalue of finite multiplicity, so for every $\varepsilon>0$ the spectral window $P_A((s-\varepsilon,s+\varepsilon))$ has infinite rank (Teschl, §6.4, (6.29)–(6.30), p. 170 (not read; unverified)).
- [Spectral integration against a projection-valued measure](../../spectral-theory/spectral-measures-and-integrals/spectral-integration-against-a-pvm.md): choose $\varepsilon$ with $s+\varepsilon<\lambda$; every $u$ in the range of that window lies in the operator domain, hence in $Q(A)$, and $q_A(u)\le(s+\varepsilon)\|u\|^2<\lambda\|u\|^2$ when $u\ne0$. Every finite-dimensional subspace of the range is therefore admissible.

## Related topics

- [Eigenvalue counting function](../../../partial-differential-equations/p-lya-s-conjecture-on-laplacian-eigenvalues/counting-function.md): counting a discrete sequence below a strict cutoff counts only eigenvalues, with their multiplicities.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=374), snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §13.2.1, (13.2.1), p. 363, and Definition 13.2.1, (13.2.2), and Remark 13.2.1, p. 364. The remark states that (13.2.2) is infinite when the open lower half-line contains a point of continuous spectrum, unlike the eigenvalue-only count (13.2.1).
- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf), 2nd ed., Graduate Studies in Mathematics 157, AMS, 2014, §6.4, (6.29)–(6.30), p. 170 (not read; unverified), for the infinite rank of every spectral window around a spectral point outside the discrete spectrum.
