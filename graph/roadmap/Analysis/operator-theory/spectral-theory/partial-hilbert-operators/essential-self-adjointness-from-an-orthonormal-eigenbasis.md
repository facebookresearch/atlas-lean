# An orthonormal eigenbasis gives essential self-adjointness

Let $A:D(A)\to H$ be a symmetric linear operator in a separable complex Hilbert space. Thus $\langle Ax,y\rangle=\langle x,Ay\rangle$ for $x,y\in D(A)$. Suppose $D(A)$ contains an orthonormal family $(e_j)$ with dense linear span in $H$, and each $e_j$ is an eigenvector: $Ae_j=\lambda_j e_j$.

Then $A$ is essentially self-adjoint: the closure of its graph is the graph of a self-adjoint operator. The restriction of $A$ to the span of the $e_j$ (finite linear combinations only) is also essentially self-adjoint. The first conclusion does not require the original domain to equal that span. Neither conclusion asserts that the original operator or its finite-span restriction is already closed.

## Depends on

- [Densely defined Hilbert operators and their adjoints](../densely-defined-hilbert-operators-and-adjoints.md): the dense domain contains the span of the given orthonormal family; self-adjointness includes equality of domains with the adjoint.
- [Closedness of a partial linear map](closed-partial-linear-map.md): graph closure is taken in the product Hilbert space.
- [Eigenvector of a linear map](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/has-eigenvector.md): the eigenvalue equation is required only on the given domain.
- [Separable space](../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md): separability is the Hilbert-space convention of this chapter.

## Proof depends on

- [A separable Hilbert space admits a countable Hilbert basis](../../../hilbert-spaces/separable-hilbert-spaces/exists-countable-hilbert-basis.md): use the dense-span property of the hypothesized Hilbert basis; a basis chosen without regard to $A$ would not suffice. For a finite sum $v=\sum_j c_j e_j$, the eigenvalues are real by symmetry, so for either sign $w_\pm=\sum_j c_j(\lambda_j\pm i)^{-1}e_j$ lies in the same finite span and $(A\pm iI)w_\pm=v$.
- [Range of a linear map as a subspace of its target](../../../../Algebra/modules/range-linear-map.md): for each of $A$ and its finite-span restriction, both shifted ranges contain the full dense span, hence are dense. Their orthogonal complements vanish, so the criterion for essential self-adjointness at $i$ and $-i$ applies to both. It requires density of the ranges here, not surjectivity of the shifts before closure.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=100), second edition, AMS Graduate Studies in Mathematics 157, §2.4, Theorem 2.22 and proof, p. 88; reality of eigenvalues for a symmetric operator in Lemma 2.21, p. 87; dense-shifted-range criterion in Corollary 2.8, §2.2, p. 75.
- Pinned Physlib: [reality of eigenvalues of a symmetric partial operator](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/QuantumMechanics/Operators/SpectralTheory/Symmetric.lean#L207-L222 "LinearPMap.IsSymmetric.pointSpectrum_real"), [defect numbers and shifted ranges](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/QuantumMechanics/Operators/SpectralTheory/Basic.lean#L308-L323), and [the criterion from vanishing of the two defect numbers](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/QuantumMechanics/Operators/SpectralTheory/Symmetric.lean#L228-L249 "LinearPMap.IsSymmetric.isEssentiallySelfAdjoint_of_defectNumber_eq_zero"). Pinned Mathlib: [a dense subspace has trivial orthogonal complement](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/InnerProductSpace/Projection/Submodule.lean#L219-L221).
- Pinned PhyslibAlpha already proves the [finite-span-domain conclusion](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/PhyslibAlpha/ProbabilisticTheory/HilbertSpace/Unbounded/RealAnalytic.lean#L94-L104 "isEssentiallySelfAdjoint_of_hilbertBasis_eigenvectors"): its domain hypothesis is equality with the algebraic span and its eigenvalues are supplied as real numbers. It is not stated for an arbitrary symmetric domain containing that span.
