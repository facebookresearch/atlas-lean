# Limit of the contrastive loss with many negatives

Fix a measurable encoder $f:\mathbb R^n\to S^{m-1}$ with $m\ge 1$, a data law $P$ on $\mathbb R^n$, a symmetric positive-pair law $Q$ with both marginals $P$, and a temperature $\tau>0$. Let $L_M(f;\tau)$ be the contrastive loss with $M$ independent negatives of law $P$, independent of the pair. As $M$ tends to infinity through positive integers,

$$
\lim_{M\to\infty}\big(L_M(f;\tau)-\log M\big)=A_\tau(f)+B_\tau(f),
$$

where the two terms are

$$
\begin{aligned}
A_\tau(f)&=-\frac{1}{\tau}\mathbb E_{(X,Y)\sim Q}\langle f(X),f(Y)\rangle,\\
B_\tau(f)&=\mathbb E_{X\sim P}\left[\log\mathbb E_{Z\sim P}
\exp\left(\frac{\langle f(Z),f(X)\rangle}{\tau}\right)\right].
\end{aligned}
$$

The inner expectation in $B_\tau$ averages over an independent draw $Z$ with $X$ held fixed.

## Depends on

- [Positive pairs and spherical encoders](positive-pairs-and-spherical-encoders.md)
- [Contrastive loss for a spherical encoder](spherical-contrastive-loss.md)
- [Unit sphere](../../../../Geometry/convex-geometry/convex-bodies/ulam-s-floating-body-problem/s.md)
- [Measurable function](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Independent random variables](../../../../Probability/foundations/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Real logarithm](../../../../Analysis/special-functions/elementary-transcendental-functions/real-logarithm/log.md)

## Proof depends on

- [Cauchy–Schwarz inequality in an inner product space](../../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)
- [Measurable functions of independent random variables are independent](../../../../Probability/foundations/independent-events-and-random-variables/i-indep-fun-comp.md)
- [Strong law of large numbers](../../../../Probability/distributions/continuous/continuous-distributions-sampling-identities-and/ae-tendsto-sample-mean.md)
- [Product integral as an iterated integral](../../../../MeasureTheory/integration/iterated-integrals/product-integral-as-an-iterated-integral.md)
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- Continuity of the logarithm on the positive half-line.

## Sources

- T. Wang and P. Isola, [*Understanding contrastive representation learning through alignment and uniformity on the hypersphere*](https://proceedings.mlr.press/v119/wang20k.html), ICML 2020, PMLR 119, §3, (1), p. 9931; §4, p. 9932 (symmetry); §4.2, Theorem 1, (2), p. 9934; [supplement](https://proceedings.mlr.press/v119/wang20k/wang20k-supp.pdf), §S-1.2, PDF pp. 2-3, (2), (3) and the limit calculation.
