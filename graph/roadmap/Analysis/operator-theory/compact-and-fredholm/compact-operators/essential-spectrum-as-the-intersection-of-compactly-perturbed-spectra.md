# The essential spectrum as the intersection of compactly perturbed spectra

Let $A:D(A)\to H$ be a self-adjoint operator on a separable complex Hilbert space; $A$ need not be bounded. Write $\mathcal K(H)$ for the compact bounded linear operators on $H$. Then

$$\sigma_{\mathrm{ess}}(A)=\bigcap_{\substack{K\in\mathcal K(H)\\K^*=K}}\sigma(A+K).$$

Each sum acts on $D(A)$, and each spectrum on the right is the **ordinary** spectrum: $z$ lies outside it when $A+K-zI:D(A)\to H$ has an everywhere-defined bounded inverse. On the left, the essential spectrum is the ordinary spectrum with the isolated eigenvalues of finite multiplicity removed. Multiplicity here is the dimension of $\{u\in D(A):Au=zu\}$.

## Depends on

- [Densely defined Hilbert operators and their adjoints](../../spectral-theory/densely-defined-hilbert-operators-and-adjoints.md): self-adjointness includes equality of the domains of the operator and its adjoint.
- [Separable space](../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md): the Hilbert space has a countable dense subset.
- [Adjoint of a bounded operator between Hilbert spaces](../../bounded-operators/operators-on-hilbert-space/adjoints-of-bounded-operators/hilbert-adjoint-operator.md): for the bounded perturbations the condition is equality with their Hilbert adjoints.
- [Compact subset](../../../../Topology/compactness/compact-subsets/compact-subset.md): compactness of a bounded operator means that the image of the closed unit ball has compact closure.

## Proof depends on

- [Compact operators send weakly null sequences to norm null sequences](../complete-continuity-of-compact-operators/tendsto-apply-of-is-compact-operator-of-2.md): for a singular Weyl sequence $u_n\in D(A)$ at $\lambda$, the vectors are weakly null, so $Ku_n\to0$ in norm. The residual for $A+K$ thus tends to zero as well. Applying the unbounded Weyl criterion puts $\lambda$ in the spectrum of every such sum.
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../spectral-theory/unbounded-self-adjoint-and-trace-class-operators.md): at an isolated eigenvalue $\lambda$ of finite multiplicity the singleton spectral projection $P$ picks out its full eigenspace. The restriction of $A-\lambda I$ to the orthogonal complement has a bounded inverse there, since the remaining spectrum is separated from $\lambda$.
- [Finite-rank operators are compact](../../spectral-theory/spectrum-of-finite-rank-operators/is-compact-operator-of-finite-dimensiona.md): for nonzero real $\varepsilon$, the perturbation $K=\varepsilon P$ is compact and self-adjoint. It replaces $\lambda$ by $\lambda+\varepsilon$ on the whole eigenspace without changing the complementary restriction. Thus $\lambda$ is absent from this ordinary spectrum; points outside $\sigma(A)$ are already excluded by $K=0$.

## Expansion

Attach the equivalence in Lemma 6.17, pp. 170–171, between singular Weyl sequences for a possibly unbounded self-adjoint operator and the spectrum after deletion of isolated eigenvalues of finite multiplicity. The bounded graph result and the pinned singular-sequence definition do not by themselves give that equivalence.

## Related topics

- [Essential Spectrum add compact](../../../not-yet-classified/essential-spectrum/essential-spectrum-add-compact.md): invariance in the Calkin quotient is stated there for bounded operators, not as an intersection of ordinary spectra of sums on a possibly proper domain.
- [Singular sequences and the essential spectrum of a self-adjoint operator](../../spectral-theory/spectrum-of-self-adjoint-operators/singular-sequences.md): the bounded self-adjoint case relates singular sequences, the discrete spectrum and inversion on the complement of the kernel.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=183), second edition, AMS Graduate Studies in Mathematics 157, §6.4, Lemma 6.18, (6.34), printed p. 171. The definition of the discrete spectrum, the finite-rank shift (6.32), Lemma 6.17 and the residual estimate (6.33) are on pp. 170–171. For the Hilbert-space and resolvent conventions see §2.2, p. 66, and §2.4, (2.69)–(2.71), p. 83; self-adjointness on the unchanged domain for a bounded symmetric perturbation also follows from §6.1, Theorem 6.4.
- Pinned Physlib: [resolvent of a partial operator](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/QuantumMechanics/Operators/SpectralTheory/Basic.lean#L626-L643). Pinned PhyslibAlpha [defines essential spectrum via singular sequences](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/PhyslibAlpha/ProbabilisticTheory/HilbertSpace/Unbounded/EssentialSpectrum/Defs.lean#L55-L65) and proves [invariance with relatively compact perturbation data](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/PhyslibAlpha/ProbabilisticTheory/HilbertSpace/Unbounded/EssentialSpectrum/Weyl.lean#L222-L237); the latter compares two essential spectra rather than intersecting ordinary spectra.
