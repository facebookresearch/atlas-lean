# Self-adjoint extensions of a symmetric operator with finite equal defect indices have the same essential spectrum

Let $A$ be a densely defined symmetric linear operator on a separable complex Hilbert space $H$. Suppose its defect indices are finite and equal:

$$\dim\ker(A^*-iI)=\dim\ker(A^*+iI)<\infty.$$

If $A_1$ and $A_2$ are self-adjoint operators on $H$ extending $A$ (they agree with $A$ on $D(A)$), then

$$\sigma_{\rm ess}(A_1)=\sigma_{\rm ess}(A_2).$$

Here the essential spectrum of a self-adjoint operator is its spectrum with the isolated eigenvalues of finite multiplicity removed. The conclusion does not assert that the full spectra or the domains of the two extensions coincide.

## Depends on

- [Spectrum and eigenvalues of a closed operator](../../eigenvalue-inequalities/trial-space-estimates-for-self-adjoint-operators/spectrum-and-eigenvalues-of-a-closed-operator.md)
- [Symmetric operator](../../symmetric-and-closed-unbounded-operators/symmetric-operator.md)
- [Densely defined Hilbert operators and their adjoints](../densely-defined-hilbert-operators-and-adjoints.md): the domains of the operator and its Hilbert adjoint.
- [The adjoint of a partial linear map](adjoint-of-a-partial-linear-map.md): for a partial operator $T:D(T)\to H$, its eigenspace at $\lambda$ means $\{u\in D(T):Tu=\lambda u\}$. Equivalently it is the kernel of $T-\lambda\iota_T:D(T)\to H$, where $\iota_T$ is the inclusion. Use this convention for the defect spaces of $A^*$ and for the eigenvalue multiplicities of the extensions.
- [Finite-dimensional vector space](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md): each of the two defect spaces has finite dimension.
- [Separable space](../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md): separability is the standing Hilbert-space convention in the book.

## Proof depends on

- [Extending a densely defined operator shrinks its adjoint](../../symmetric-and-closed-unbounded-operators/adjoint-reverses-inclusion.md)
- [Finite-rank operators are compact](../spectrum-of-finite-rank-operators/is-compact-operator-of-finite-dimensiona.md): take the common nonreal resolvent point $i$ and put $R_j=(A_j-iI)^{-1}$. Since $A\subseteq A_j=A_j^*$, adjoint inclusion gives $A_j\subseteq A^*$. Thus $R_jx\in D(A^*)$ and $(A^*-iI)R_jx=x$ for every $x\in H$. Subtracting places the range of the bounded difference $R_1-R_2$ in $\ker(A^*-iI)$, so its rank is finite and it is compact. Apply Weyl’s resolvent comparison at $i$.

## Expansion

Attach the unbounded self-adjoint resolvent comparison in Theorem 6.19, pp. 171–172. If using the pinned singular-sequence formulation, use Lemma 6.17, pp. 170–171, to identify its essential spectrum with the spectrum minus isolated eigenvalues of finite multiplicity.

## Related topics

- [Singular sequences and the essential spectrum](../spectrum-of-self-adjoint-operators/mem-essential-spectrum-tfae.md): the base equivalence between singular sequences, the Calkin spectrum and removal of isolated finite-multiplicity eigenvalues is stated for bounded self-adjoint operators; the two extensions here may be unbounded.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=184), second edition, AMS Graduate Studies in Mathematics 157, §6.4, Theorem 6.20 and proof, p. 172; the essential-spectrum definition is on p. 170, and Theorem 6.19, (6.35)–(6.36), is on pp. 171–172. For the defect spaces and the resolvent formula see §2.6, (2.104), p. 91, and Lemma 2.30, (2.115)–(2.116), p. 94. The ambient Hilbert-space convention is on p. 66.
- Pinned Physlib provides [the nonreal resolvent point](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/QuantumMechanics/Operators/SpectralTheory/SelfAdjoint.lean#L69-L78) and defines [defect through orthogonal complements of shifted ranges](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/QuantumMechanics/Operators/SpectralTheory/Basic.lean#L308-L323). Pinned PhyslibAlpha proves [Weyl invariance at $i$ given compact resolvent difference](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/PhyslibAlpha/ProbabilisticTheory/HilbertSpace/Unbounded/EssentialSpectrum/Weyl.lean#L175-L186) for its [singular-sequence definition of the essential spectrum](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/PhyslibAlpha/ProbabilisticTheory/HilbertSpace/Unbounded/EssentialSpectrum/Defs.lean#L55-L66). It takes compactness as an assumption, rather than inferring it from the defect indices.
