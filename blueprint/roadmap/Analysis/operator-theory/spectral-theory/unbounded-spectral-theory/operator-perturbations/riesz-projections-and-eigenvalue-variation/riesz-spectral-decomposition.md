# The Riesz projection separates the operator spectra

E=P(E) direct_sum(I-P)(E) decomposes A. The restriction on P(E) is bounded and has exactly the inside spectral part; the complementary closed restriction has exactly the outside spectral part. A zero summand contributes the empty spectrum; all nonzero summands use the shared bounded-inverse spectral definition.

## Proof sketch

Write Q=I-P, M=P(E) and N=Q(E). Bounded idempotency makes M,N closed Banach subspaces, and domain commutation gives D(A)=M direct_sum(D(A) intersection N), with M contained in D(A). For each fixed z outside the circle define K1(z)=(2pi i)^-1 integral_Gamma R(w)P/(z-w) dw. For each fixed z inside define K2(z)=-(2pi i)^-1 integral_Gamma R(w)Q/(z-w) dw. Take these integrals in L(E,D(A)_graph): R(w) has this bounded, norm-continuous lift because AR(w)=wR(w)-I, and the graph domain is complete. Their E-valued versions agree through the bounded inclusion. Commutation under the integral gives PK1=K1P=K1 and QK2=K2Q=K2, so the ranges lie in D(A) intersection M and D(A) intersection N. Integrating (z-A)R(w)=I+(z-w)R(w) and its right-domain analogue proves (z-A)K1=P and K1(z-A)=P outside, and (z-A)K2=Q and K2(z-A)=Q inside: integral R(w)P/(2pi i)=P, integral R(w)Q=0, and integral dw/(z-w) is 0 outside and -2pi i inside. Thus K1 restricted to M and K2 restricted to N are bounded two-sided inverses of the respective restrictions. Points on Gamma are already in rho(A), and their resolvents restrict to both summands. Hence the two restricted spectra are contained in the inside/outside parts. If a spectral point of A were absent from both restricted spectra, the sum of their bounded inverse blocks would invert z-A, a contradiction. This proves equality of the two parts. The boundedness of A on M is the previously proved bounded moment AP. A zero summand is treated by the explicit empty-spectrum convention. No analytic-continuation resolvent lemma or parameter-integral differentiation theorem is used in this fixed-z proof.

## Depends on

- [The Riesz spectral projection on a resolvent circle](riesz-spectral-projection.md)

## Proof depends on

- [The Riesz contour operator is a projection](riesz-projection-idempotent.md)
- [The Riesz projection has bounded operator-domain range and commutes with A](riesz-projection-domain-and-commutation.md)
- [Banach-valued Cauchy theorem for a finite homologous cycle](../bounded-holomorphy-and-graph-models/banach-cauchy-for-finite-cycles.md)
- [Winding of a circle about an interior point](../../../../../complex-analysis/cauchy-theory/finite-curve-and-banach-comparisons/native-circle-path-interior-winding.md)
- [Winding number of a circle around an exterior point](../../../../../complex-analysis/cauchy-theory/winding-numbers-of-closed-piecewise-c1-paths/winding-number-circle-path-of-not-mem-cl.md)
- [A closed operator has a complete graph-norm domain](../../../../strongly-continuous-semigroups/analytic-semigroups/sectorial-resolvents/closed-operator-graph-domain-complete.md)
- [A continuous linear map commutes with an interval Bochner integral](../../../../../../MeasureTheory/integration/linear-and-affine-interval-comparisons/continuous-linear-map-interval-integral.md)
- [Banach circle-path and circle-integral comparison](../../../../../complex-analysis/cauchy-theory/finite-curve-and-banach-comparisons/banach-circle-path-integral-comparison.md)

## Sources

- Tosio Kato, Perturbation Theory for Linear Operators, corrected second edition(1980), Classics in Mathematics reprint, Springer,1995, ISBN3-540-58661-X — [source edition](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/kato1.pdf), III Theorem6.17, full spectral-extension proof(6.21)–(6.25), pp.178–179.
