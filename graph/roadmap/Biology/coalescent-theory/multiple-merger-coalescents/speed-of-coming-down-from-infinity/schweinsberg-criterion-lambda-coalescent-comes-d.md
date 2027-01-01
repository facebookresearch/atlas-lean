# Schweinsberg's criterion for coming down from infinity

Let $\Lambda$ be a nonzero finite measure on $[0,1]$ with
$\Lambda(\{1\})=0$. For the
[Λ-coalescent on the natural numbers](lambda-coalescent-on-n-as-a-time-indexed-cadlag.md)
started from singletons, let $\gamma_b>0$, $b\ge2$, be the
[block-count drift](../block-count-drift-of-coalescents/block-drift.md).
It comes down from infinity, meaning almost surely finitely many blocks
at every positive time, if and only if

$$\sum_{b=2}^\infty\gamma_b^{-1}<\infty.$$

Otherwise it has infinitely many blocks at every positive time almost
surely. The series criterion is also equivalent to [Grey's condition](grey-condition.md)
for its [Laplace exponent](psi.md).
For unit-rate Kingman, $\gamma_b=\binom b2$ and the inverse-drift sum is two.
For the Bolthausen--Sznitman coalescent with uniform $\Lambda$,
$\gamma_b=b\sum_{k=2}^b1/k\sim b\log b$, so the sum diverges and it stays
infinite. The Beta$(2-\alpha,\alpha)$ coalescent, $0<\alpha<2$, comes down
if and only if $\alpha>1$.
The excluded zero measure has no mergers; treating its real reciprocals
as zero would give a false criterion.

## Depends on

- [Block-count drift](../block-count-drift-of-coalescents/block-drift.md)
- [The Λ-coalescent on the natural numbers](lambda-coalescent-on-n-as-a-time-indexed-cadlag.md)
- [Grey's condition](grey-condition.md)
- [The Laplace exponent](psi.md)
- [The Beta-coalescent measure](../merger-rates-and-beta-coalescents/beta-lambda.md)

## Proof depends on

- [Sufficiency](sufficiency-sum-1-gamma-b-infinity-implies-comin.md)
- [Necessity](necessity-coming-down-from-infinity-implies-sum.md)
- [Entrance dichotomy and finite expected absorption](entrance-dichotomy-and-finite-expected-absorption.md)
- [Integral form of the block-count drift](../block-count-drift-of-coalescents/block-drift-eq-integral.md)
- [The drift kernel](../block-count-drift-of-coalescents/drift-kernel.md)
- [Closed form of the drift kernel](../block-count-drift-of-coalescents/sq-mul-drift-kernel.md)
- [The Laplace kernel](psi-kernel.md)
- [Cutoff independence of Grey's condition](grey-condition-iff.md)
- [Integral test: integrability implies summability](../../../../Analysis/sequences-and-series/convergence/convergence-tests/sum-integral-comparisons/integral-test-integrability-implies-summability.md)
- [Integral test: summability implies integrability](../../../../Analysis/sequences-and-series/convergence/convergence-tests/sum-integral-comparisons/integral-test-summability-implies-integrability.md)
- [Kingman's drift](../block-count-drift-of-coalescents/block-drift-dirac-zero.md)
- [The uniform-measure drift](../block-count-drift-of-coalescents/block-drift-volume.md)
- [Harmonic number error bound](../../../../NumberTheory/special-numbers/harmonic-numbers/harmonic-numbers-and-the-euler-mascheroni-consta/abs-harmonic-sub-log-sub-euler-mascheron.md)
- [The Beta-coalescent measure has mass one](../merger-rates-and-beta-coalescents/is-probability-measure-beta-lambda.md)
- [The Beta-coalescent measure on the real line](map-val-beta-lambda.md)
- [Normalization of the beta density](../../../../Probability/distributions/continuous/beta-laws-and-order-statistics/beta-distribution/integral-beta-pdfreal.md)
- [The uniform Beta-coalescent measure at $\alpha=1$](../merger-rates-and-beta-coalescents/beta-lambda-one.md)
- [Growth of the Beta-coalescent Laplace exponent for $1<\alpha<2$](tendsto-psi-div-rpow-beta-lambda.md)
- [The $p$-series test](../../../../Analysis/sequences-and-series/convergence/convergence-tests/the-threshold-for-convergence-of-a-p-series/reciprocal-real-powers-on-the-natural-numbers.md)

## Sources

- J. Schweinsberg, "A necessary and sufficient condition for the Λ-coalescent to come down from infinity", Electronic Communications in Probability 5 (2000), 1--11, <https://www.maths.tcd.ie/EMIS/journals/EJP-ECP/article/download/1013/1013-3391-1-PB.pdf>, Theorem 1 and its standing no-atom-at-one assumption on p. 2; Lemmas 6--9; Example 15 on p. 10.
- N. Berestycki, *Recent progress in coalescent theory* (2009), <https://arxiv.org/abs/0909.3985>, Section 3.1.5, Theorems 3.6--3.7, Corollary 3.2 and the subsequent Grey-condition remark.
