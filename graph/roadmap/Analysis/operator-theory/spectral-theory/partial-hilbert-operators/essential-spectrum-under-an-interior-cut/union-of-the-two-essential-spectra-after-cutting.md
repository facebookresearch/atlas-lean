# Union of the two essential spectra after cutting

On an open interval $I=(a,b)$ take real coefficients with $p^{-1},q,r\in L^1_{\rm loc}(I)$ and $p,r>0$ almost everywhere. Let $A_0$ be the compactly supported restriction of $\tau f=r^{-1}(-(pf')'+qf)$ in $L^2(I,r\,dx)$: its vectors are the compactly supported members of the maximal domain, where $f,pf'$ have locally absolutely continuous representatives and $\tau f\in L^2(I,r\,dx)$. Fix $c\in(a,b)$. Let $A$ be a self-adjoint extension of $A_0$ on $I$, and let $A_{ac}$ and $A_{cb}$ be any self-adjoint realizations of the same expression on $(a,c)$ and $(c,b)$ extending their respective compactly supported restrictions. Then

$$\sigma_{\rm ess}(A)=\sigma_{\rm ess}(A_{ac})\cup\sigma_{\rm ess}(A_{cb}).$$

The essential spectrum excludes isolated eigenvalues of finite multiplicity. No matching condition between the two separately chosen domains at $c$ is required.

## Depends on

- [Spectrum and eigenvalues of a closed operator](../../../eigenvalue-inequalities/trial-space-estimates-for-self-adjoint-operators/spectrum-and-eigenvalues-of-a-closed-operator.md)
- [Densely defined Hilbert operators and their adjoints](../../densely-defined-hilbert-operators-and-adjoints.md)
- [Absolutely continuous function on an interval](../../../../../MeasureTheory/real-functions/absolutely-continuous-functions/absolute-continuity-on-an-interval/absolutely-continuous-on-interval.md)
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)

## Proof depends on


- [Common symmetric restriction at an interior cut](common-symmetric-restriction-at-an-interior-cut.md): compare the original realization with the decoupled direct sum by their common restriction; the pre-cut domains need not be equal.
- [Projection-valued measures on a Hilbert space](../../spectral-measures-and-integrals/projection-valued-measures.md): test the rank of the spectral projection on each open interval centered at the candidate spectral value.
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md): uniqueness of the spectral resolution identifies the projections of the two-summand self-adjoint operator.
- [Range of a direct sum operator](../../../bounded-operators/adjoints-projections-and-block-operators/direct-sums-of-operators/range-prod-map.md): apply only to the bounded spectral projections on a neighborhood, not to the unbounded differential operators. Algebraically the range is the product of the two projection ranges; the finite Hilbert-product norm instead of the maximum norm does not change this range. Two finite-rank neighborhoods can be shrunk to the same neighborhood.
- [Finite-rank resolvent difference of self-adjoint extensions](finite-rank-extension-resolvent-difference.md)
- [Transfer of a singular Weyl sequence by a resolvent](compact-resolvent-weyl-sequence-transfer.md)

## Expansion

Attach the finite-defect extension comparison (Teschl, §6.4, Theorem 6.20, p. 172) for the common cut restriction. The finite-rank resolvent difference supplies the compactness hypothesis of Weyl’s resolvent comparison (Theorem 6.19, pp. 171–172). To complete that comparison, attach both directions of the singular Weyl criterion (Lemma 6.17, pp. 170–171): essential-spectrum membership provides a singular Weyl sequence, and the transferred sequence establishes membership for the other operator. Separately, attach the infinite-local-rank characterization ((6.30), p. 170): a real parameter belongs to the essential spectrum exactly when the spectral projection on every open interval centered there has infinite-dimensional range. This is the step that turns the block spectral projections into the union of the two essential spectra.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=241), 2nd ed., AMS Graduate Studies in Mathematics 157, §9.2, Theorem 9.11, (9.34), p. 229; §6.4, spectral-projection description of the essential spectrum (6.29)–(6.30), p. 170, and Theorem 6.20, p. 172.
