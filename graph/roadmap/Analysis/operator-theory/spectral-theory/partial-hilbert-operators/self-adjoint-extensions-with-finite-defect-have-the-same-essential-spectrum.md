# Self-adjoint extensions of a symmetric operator with finite equal defect indices have the same essential spectrum

Let $A$ be a densely defined symmetric linear operator on a separable complex Hilbert space $H$. Suppose its defect indices are finite and equal:

$$\dim\ker(A^*-iI)=\dim\ker(A^*+iI)<\infty.$$

If $A_1$ and $A_2$ are self-adjoint operators on $H$ extending $A$ (they agree with $A$ on $D(A)$), then

$$\sigma_{\rm ess}(A_1)=\sigma_{\rm ess}(A_2).$$

Here the essential spectrum of a self-adjoint operator is its spectrum with the isolated eigenvalues of finite multiplicity removed. The conclusion does not assert that the full spectra or the domains of the two extensions coincide.

## Depends on

- [Densely defined Hilbert operators and their adjoints](../densely-defined-hilbert-operators-and-adjoints.md): symmetry means that the inner-product pairing is unchanged on interchanging the action of the operator between its two arguments on its domain; a self-adjoint operator equals its adjoint in domain and values.
- [The adjoint of a partial linear map](adjoint-of-a-partial-linear-map.md): the two defect spaces are eigenspaces of the adjoint on its actual domain at $+i$ and $-i$.
- [Finite-dimensional vector space](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md): each of the two defect spaces has finite dimension.
- [Separable space](../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md): separability is the standing Hilbert-space convention in the book.
- [Eigenspace of a linear map](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenspace.md): the multiplicity removed at an isolated eigenvalue is the dimension of its eigenspace.

## Proof depends on

- [Finite-rank operators are compact](../spectrum-of-finite-rank-operators/is-compact-operator-of-finite-dimensiona.md): write $R_j=(A_j-iI)^{-1}$, which is bounded on $H$. The defect-space resolvent formula gives $\operatorname{Ran}(R_1-R_2)\subseteq\ker(A^*-iI)$: the output uses the defect space at $i$, not at $-i$. The finite-rank difference is therefore compact. Weyl’s resolvent comparison at this common nonreal point gives equality of essential spectra.

## Expansion

Attach the finite-defect resolvent comparison from Lemma 2.30 and the passage from compact resolvent difference to equality of essential spectra for possibly unbounded self-adjoint operators from Theorem 6.19, used together in Theorem 6.20.

## Related topics

- [Singular sequences and the essential spectrum](../spectrum-of-self-adjoint-operators/mem-essential-spectrum-tfae.md): the base equivalence between singular sequences, the Calkin spectrum and removal of isolated finite-multiplicity eigenvalues is stated for bounded self-adjoint operators; the two extensions here may be unbounded.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=184), second edition, AMS Graduate Studies in Mathematics 157, §6.4, Theorem 6.20 and proof, p. 172; the essential-spectrum definition is on p. 170, and Theorem 6.19, (6.35)–(6.36), is on pp. 171–172. For the defect spaces and the resolvent formula see §2.6, (2.104), p. 91, and Lemma 2.30, (2.115)–(2.116), p. 94. The ambient Hilbert-space convention is on p. 66.
- Pinned Physlib provides [the nonreal resolvent point](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/QuantumMechanics/Operators/SpectralTheory/SelfAdjoint.lean#L69-L78) and defines [defect through orthogonal complements of shifted ranges](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/QuantumMechanics/Operators/SpectralTheory/Basic.lean#L308-L323). Pinned PhyslibAlpha proves [Weyl invariance at $i$ given compact resolvent difference](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/PhyslibAlpha/ProbabilisticTheory/HilbertSpace/Unbounded/EssentialSpectrum/Weyl.lean#L175-L186) for its [singular-sequence definition of the essential spectrum](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/PhyslibAlpha/ProbabilisticTheory/HilbertSpace/Unbounded/EssentialSpectrum/Defs.lean#L55-L66). It takes compactness as an assumption, rather than inferring it from the defect indices.
