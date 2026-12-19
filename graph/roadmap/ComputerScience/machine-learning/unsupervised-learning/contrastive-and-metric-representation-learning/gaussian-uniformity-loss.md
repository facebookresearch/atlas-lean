# Uniformity loss from the Gaussian potential

Let $f$ be a spherical encoder with data law $P$. For $t>0$ and unit vectors $u,v$ in the feature space, write $G_t(u,v)=\exp(-t\|u-v\|_2^2)$. With $X$ and $Z$ drawn independently from $P$, the uniformity loss takes the natural logarithm of the mean potential:

$$
L_{\mathrm{uniform}}(f;t)=\log\mathbb E\big[G_t(f(X),f(Z))\big].
$$

## Depends on

- [Positive pairs and spherical encoders](positive-pairs-and-spherical-encoders.md)
- [Unit sphere](../../../../Geometry/convex-geometry/convex-bodies/ulam-s-floating-body-problem/s.md)
- [Independent random variables](../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Real logarithm](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)

## Proof depends on

None.

## Sources

- T. Wang and P. Isola, [*Understanding contrastive representation learning through alignment and uniformity on the hypersphere*](https://proceedings.mlr.press/v119/wang20k.html), ICML 2020, PMLR 119, §4.1.2, p. 9933 (kernel and parameter); §5, p. 9934 (loss with the two encoded inputs).
