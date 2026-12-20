# Fourier expansion on the range of a compact symmetric operator

Let $H_0$ be a complex inner-product space. Its inner product is conjugate-linear in the first variable, linear in the second, and induces the norm $\|x\|=\sqrt{\langle x,x\rangle}$; this norm need not be complete. Let $A:H_0\to H_0$ be an everywhere-defined compact symmetric linear operator: $\langle v,Aw\rangle=\langle Av,w\rangle$ for all $v,w\in H_0$, and images of bounded sequences have subsequences converging in $H_0$ itself. Write $\langle u_j,u_k\rangle=\delta_{jk}$ for orthonormality. There is an orthonormal family $(u_j)$ with $Au_j=\alpha_j u_j$ and $\alpha_j\in\mathbb R$. In finite dimension it may be indexed by $0\le j<\dim H_0$; in infinite dimension it may be indexed by $j\in\mathbb N$ with $\alpha_j\to0$. For this family,

$$f=\sum_j\langle u_j,f\rangle u_j\qquad\text{for every } f\in\operatorname{Ran}(A).$$

The series converges in the norm of $H_0$. If the range of $A$ is dense, these same eigenvectors form an orthonormal basis: the expansion holds for every $f\in H_0$. Without that hypothesis the displayed conclusion concerns range vectors, not all of $H_0$.

## Depends on

- [Eigenvector of a linear map](../../../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/has-eigenvector.md)
- [Range of a linear map as a subspace of its target](../../../../../Algebra/modules/range-linear-map.md)
- [Closure of a subset](../../../../../Topology/topological-spaces/open-and-closed-sets/closure-of-subset.md)

## Proof depends on

- [An extremal eigenvalue for a compact symmetric operator before completion](norm-attaining-eigenvalue-on-an-inner-product-space.md): successively restrict to the orthogonal complement of the vectors already chosen. Symmetry makes this closed subspace invariant; compactness passes to the restriction because its image limits remain in the subspace. On every nonzero remaining space take a unit eigenvector; if the restricted operator is zero, continue with zero eigenvalues while the remaining space is nonzero. If infinitely many $|\alpha_j|$ stayed above some positive number, $u_j/\alpha_j$ on that subsequence would be bounded, but its images would be orthonormal and hence have no Cauchy subsequence.
- [Finite-dimensional subspaces are complete](../../../../../Topology/topological-modules/complete-of-finite-dimensional.md): the finite spans are complete even when the ambient space is not.
- [A complete subspace has an orthogonal projection](../../../../hilbert-spaces/of-complete-space.md): project an arbitrary vector onto such a span; the residual is orthogonal to the span.
- [Orthonormal expansion in a finite span](../../../../../LinearAlgebra/matrix-decompositions/iterative-methods-for-linear-systems/arnoldi-and-lanczos-iterations/eq-sum-inner-smul-of-mem-span.md): expand the projected vector; orthogonality of the residual identifies its coefficients with those of the original vector.
- [Distance to a subspace as the norm of the projection residual](../../../../hilbert-spaces/derivatives-of-the-norm/inf-dist-eq-norm-sub-star-projection.md): the finite Fourier projection is a nearest point, as needed for the dense-range conclusion.
- [Bounded linear operator between normed spaces, and its operator norm](../../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md): let $P_n$ be the projection onto the span through $u_n$. Symmetry gives $P_nAg=AP_ng$. On the residual complement the restricted norm is $|\alpha_{n+1}|$ whenever there is a next vector. Thus $\|Ag-P_nAg\|\le |\alpha_{n+1}|\,\|g\|$; if the restriction has become zero, the error vanishes. For dense range, first approximate a general vector by a range vector and then by a finite eigenvector sum. The nearest-point property gives convergence of its Fourier projections.

## Expansion

Attach inheritance of compactness and symmetry by restriction to the closed invariant complements after (5.41), a verification posed to the reader on p. 151.

## Related topics

- [Spectral theorem for compact self-adjoint operators (range decomposition form)](../spectral-theorem-range-decomposition.md): the Hilbert-space result describes a closed range span and a complementary kernel; neither a completion nor a general orthogonal splitting of the ambient space is used here.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=162), author-hosted preliminary version, AMS Graduate Studies in Mathematics 140, §5.2, inner-product convention (5.19)–(5.20), p. 146; Theorem 5.6 and (5.42), pp. 151–152; finite orthogonal projection and best approximation in Lemma 5.3, (5.28)–(5.30), p. 148; basis convention in (5.32)–(5.34), p. 149. Given an available orthogonal projection, pinned Mathlib gives the [projection minimum](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/InnerProductSpace/Projection/Basic.lean#L227-L230 "Submodule.starProjection_minimal").
