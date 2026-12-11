# Fourier expansion on the range of a compact symmetric operator

Let $H_0$ be a complex inner-product space, with inner product linear in the second variable, and $A:H_0\to H_0$ an everywhere-defined compact symmetric linear operator. Compactness means that images of bounded sequences have subsequences converging in $H_0$ itself. There is a finite or countable orthonormal family $(u_j)$ with $Au_j=\alpha_j u_j$, $\alpha_j\in\mathbb R$, such that the eigenvalues tend to zero in the infinite case and

$$f=\sum_j\langle u_j,f\rangle u_j\qquad\text{for every } f\in\operatorname{Ran}(A).$$

The series converges in the norm of $H_0$. If the range of $A$ is dense, these same eigenvectors form an orthonormal basis: the expansion holds for every $f\in H_0$. Without that hypothesis the displayed conclusion concerns range vectors, not all of $H_0$.

## Depends on

- [Eigenvector of a linear map](../../../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/has-eigenvector.md)
- [Closure of a subset](../../../../../Topology/topological-spaces/open-and-closed-sets/closure-of-subset.md)
- [Hilbert space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md): the distinction is between an inner-product space and its completion.

## Proof depends on

- [An extremal eigenvalue for a compact symmetric operator before completion](norm-attaining-eigenvalue-on-an-inner-product-space.md): successively restrict to the orthogonal complement of the vectors already chosen. Symmetry makes this closed subspace invariant; compactness passes to the restriction because its image limits remain in the subspace. Take a unit eigenvector at each nonzero restricted norm, stopping if that norm is zero. If infinitely many $|\alpha_j|$ stayed above some positive number, $u_j/\alpha_j$ on that subsequence would be bounded, but its images would be orthonormal and hence have no Cauchy subsequence.
- [Orthonormal expansion in a finite span](../../../../../LinearAlgebra/matrix-decompositions/arnoldi-and-lanczos-iterations/eq-sum-inner-smul-of-mem-span.md): write $P_n$ for the orthogonal projection onto the finite span through $u_n$, given by the finite Fourier sum. The residual is orthogonal to the span; Pythagoras gives $\|g-P_ng\|\le\|g\|$ and shows that the projection is the nearest point. Symmetry gives $P_nAg=AP_ng$.
- [Bounded linear operator between normed spaces, and its operator norm](../../../bounded-operators/bounded-linear-operator.md): on the residual complement the restricted norm is $|\alpha_{n+1}|$ as long as the construction continues. Thus $\|Ag-P_nAg\|\le |\alpha_{n+1}|\,\|g\|$; if the restriction has become zero, the error vanishes. For dense range, first approximate a general vector by a range vector and then by a finite eigenvector sum. The nearest-point property gives convergence of its Fourier projections.

## Related topics

- [Spectral theorem for compact self-adjoint operators (range decomposition form)](../spectral-theorem-range-decomposition.md): the Hilbert-space result describes a closed range span and a complementary kernel; neither a completion nor a general orthogonal splitting of the ambient space is used here.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=161), author-hosted preliminary version, AMS Graduate Studies in Mathematics 140, §5.2, Theorem 5.6 and (5.42), pp. 151–152; finite orthogonal projection and best approximation in Lemma 5.3, (5.28)–(5.31), p. 148; basis convention in (5.32)–(5.34), p. 149. Pinned Mathlib gives the [projection minimum](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/InnerProductSpace/Projection/Basic.lean#L227-L230 "Submodule.starProjection_minimal") and [orthogonality for distinct eigenvalues](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/InnerProductSpace/Spectrum.lean#L100-L110 "LinearMap.IsSymmetric.orthogonalFamily_eigenspaces").
