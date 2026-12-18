# Defect indices count limit-circle ends

On an open interval $I=(a,b)$ take real coefficients with $p^{-1},q,r\in L^1_{\rm loc}(I)$ and $p,r>0$ almost everywhere. Let $A_0$ be the compactly supported restriction of $\tau f=r^{-1}(-(pf')'+qf)$ in $L^2(I,r\,dx)$: its vectors are the compactly supported members of the maximal domain, where $f,pf'$ have locally absolutely continuous representatives and $\tau f\in L^2(I,r\,dx)$. An end is limit circle when all solutions of $\tau u=iu$ are square integrable with weight $r$ near that end, and limit point otherwise. The two defect indices $d_\pm=\dim\ker(A_0^*\mp iI)$ both equal the number of limit-circle ends. In particular the common index is zero, one, or two.

## Depends on

- [Densely defined Hilbert operators and their adjoints](../../densely-defined-hilbert-operators-and-adjoints.md)
- [The adjoint of a partial linear map](../adjoint-of-a-partial-linear-map.md)
- [Absolutely continuous function on an interval](../../../../../MeasureTheory/real-functions/absolutely-continuous-functions/absolute-continuity-on-an-interval/absolutely-continuous-on-interval.md)
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)

## Expansion

Attach the endpoint characterization from Theorem 9.9 that identifies vanishing of the endpoint Wronskian on the maximal domain with the limit-point criterion at $i$. This identification connects the linked results to the global dimension count: with two limit-point ends the maximal realization is self-adjoint and has no eigenvector at $i$; with one limit-point end, square integrability there selects a one-dimensional subspace of the two-dimensional solution space, and the other end adds no restriction; with two limit-circle ends the full solution space is square integrable. The maximal-adjoint identification turns this count into the positive defect index, and conjugation gives the same count for the negative defect index.

## Proof depends on

- [Maximal adjoint of the compactly supported realization](../../../../ordinary-differential-equations/boundary-value-problems-and-sturm-theory/sturm-liouville-dirichlet-problem/minimal-and-maximal-sturm-liouville-domains/maximal-adjoint-of-the-compactly-supported-realization.md)
- [Initial data determine a Sturm–Liouville solution](sturm-liouville-initial-value-problem.md)
- [Self-adjoint separated Sturm–Liouville realization](separated-sturm-liouville-realization.md)
- [A nonzero square-integrable solution near a chosen endpoint](endpoint-square-integrable-solution.md)
- [Conjugation exchanges the two defect spaces](conjugation-exchanges-defect-spaces.md)

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=241), 2nd ed., AMS Graduate Studies in Mathematics 157, §9.2, proof of Theorem 9.11, first paragraph, p. 229, with Theorem 9.9, pp. 227–228; §9.1, (9.1)–(9.3), Theorem 9.1, (9.11) and Lemma 9.4, pp. 217–220; §2.6, (2.104), p. 91, and §2.7, (2.117), p. 95. See also Theorem 9.6, p. 223, and Lemma 9.7, pp. 224–225, for the no-boundary-condition realization at two limit-point ends and the endpoint solutions, respectively; §2.6, Theorem 2.29, p. 93, for equality of the two indices under conjugation.
