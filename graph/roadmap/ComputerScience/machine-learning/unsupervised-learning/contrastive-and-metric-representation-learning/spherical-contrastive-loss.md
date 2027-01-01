# Contrastive loss for a spherical encoder

Let $f$ be a spherical encoder with data law $P$ and positive pair $(X,Y)\sim Q$. Fix a temperature $\tau>0$ and an integer $M\ge 1$. Draw the negatives $Z_1,\ldots,Z_M$ independently from $P$, independently of the pair.

Write $s(a,b)=\langle f(a),f(b)\rangle/\tau$ for the scaled Euclidean inner product of the two features. The contrastive loss is

$$
L_M(f;\tau)=\mathbb E\left[-\log
\frac{\exp s(X,Y)}{\exp s(X,Y)+\sum_{i=1}^M\exp s(Z_i,Y)}\right],
$$

where the expectation includes the pair and all the negatives, and $\log$ is natural.

## Depends on

- [Positive pairs and spherical encoders](positive-pairs-and-spherical-encoders.md)
- [Independent random variables](../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Real logarithm](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)

## Proof depends on

None.

## Sources

- T. Wang and P. Isola, [*Understanding contrastive representation learning through alignment and uniformity on the hypersphere*](https://proceedings.mlr.press/v119/wang20k.html), ICML 2020, PMLR 119, §3, (1), p. 9931.
