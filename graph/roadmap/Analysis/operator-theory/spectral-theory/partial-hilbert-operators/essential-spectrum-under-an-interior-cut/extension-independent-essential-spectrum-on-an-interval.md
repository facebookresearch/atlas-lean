# Extension-independent essential spectrum on an interval

On an open interval $I=(a,b)$ take real coefficients with $p^{-1},q,r\in L^1_{\rm loc}(I)$ and $p,r>0$ almost everywhere. Let $A_0$ be the compactly supported restriction of $\tau f=r^{-1}(-(pf')'+qf)$ in $L^2(I,r\,dx)$: its vectors are the compactly supported members of the maximal domain, where $f,pf'$ have locally absolutely continuous representatives and $\tau f\in L^2(I,r\,dx)$. If $A$ and $B$ are any two self-adjoint extensions of $A_0$, then $\sigma_{\rm ess}(A)=\sigma_{\rm ess}(B)$. Here the essential spectrum means the spectrum after isolated eigenvalues of finite multiplicity have been removed. This assertion concerns only that part of the spectrum; the domains of $A$ and $B$ need not coincide.

## Depends on

- [Spectrum and eigenvalues of a closed operator](../../../eigenvalue-inequalities/trial-space-estimates-for-self-adjoint-operators/spectrum-and-eigenvalues-of-a-closed-operator.md)
- [Densely defined Hilbert operators and their adjoints](../../densely-defined-hilbert-operators-and-adjoints.md)
- [Absolutely continuous function on an interval](../../../../../MeasureTheory/real-functions/absolutely-continuous-functions/absolute-continuity-on-an-interval/absolutely-continuous-on-interval.md)
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)

## Proof depends on

- [Defect indices count limit-circle ends](defect-indices-count-limit-circle-ends.md): the common index is finite even when one or both endpoints are singular.
- [Finite-rank operators are compact](../../spectrum-of-finite-rank-operators/is-compact-operator-of-finite-dimensiona.md): at $z=i$ write $R_A=(A-iI)^{-1}$ and $R_B=(B-iI)^{-1}$. As $A,B\subseteq A_0^*$, both $(A_0^*-iI)R_A$ and $(A_0^*-iI)R_B$ are the identity. The bounded difference $R_A-R_B$ therefore has range in the finite-dimensional defect space $\ker(A_0^*-iI)$, so it is compact.
- [Compact resolvent differences preserve the essential spectrum](compact-resolvent-differences-preserve-the-essential-spectrum.md)

## Expansion


Weyl’s theorem supplies the final implication at $z=i$: compactness of the resolvent difference gives equality of the essential spectra. The remaining prerequisite is the endpoint defect-index argument that makes $\ker(A_0^*-iI)$ finite dimensional even when one or both endpoints are singular.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=241), 2nd ed., AMS Graduate Studies in Mathematics 157, §9.2, first assertion of Theorem 9.11 and proof, p. 229; §6.4, essential spectrum, p. 170, and Theorems 6.19–6.20, pp. 171–172; §2.6, Lemma 2.30, p. 94.
