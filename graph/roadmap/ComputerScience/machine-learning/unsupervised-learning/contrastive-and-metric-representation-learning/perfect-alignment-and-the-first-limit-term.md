# Perfect alignment minimizes the first limit term

Fix the input dimension $n$, the feature dimension $m\ge 1$, the data law $P$ on $\mathbb R^n$, a symmetric positive-pair law $Q$ with marginals $P$ and a temperature $\tau>0$. Among all measurable encoders from $\mathbb R^n$ to $S^{m-1}$, $f$ minimizes the first term

$$
A_\tau(f)=-\frac{1}{\tau}\mathbb E_{(X,Y)\sim Q}\langle f(X),f(Y)\rangle
$$

if and only if it is perfectly aligned: $f(X)=f(Y)$ for $Q$-almost every pair $(X,Y)$.

## Depends on

- [Positive pairs and spherical encoders](positive-pairs-and-spherical-encoders.md)
- [Limit of the contrastive loss with many negatives](contrastive-loss-limit.md)
- [Unit sphere](../../../../Geometry/convex-geometry/convex-bodies/ulam-s-floating-body-problem/s.md)
- [Measurable function](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Almost everywhere](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Alignment loss for positive pairs](positive-pair-alignment-loss.md) at exponent $2$.
- [A nonnegative function with integral zero vanishes almost everywhere](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-eq-zero-iff.md), applied to the Bochner integral through [Integral of a nonnegative integrable function](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/of-real-integral-eq-lintegral-of-real.md).
- The squared distance identity for unit vectors and the existence of a constant encoder.

## Sources

- T. Wang and P. Isola, [*Understanding contrastive representation learning through alignment and uniformity on the hypersphere*](https://proceedings.mlr.press/v119/wang20k.html), ICML 2020, PMLR 119, §4.2, definition of perfect alignment, p. 9933, and Theorem 1, (2), item 1, p. 9934; [supplement](https://proceedings.mlr.press/v119/wang20k/wang20k-supp.pdf), §S-1.2, PDF pp. 4 and 8 (proof of item 1 and relation to the alignment loss).
