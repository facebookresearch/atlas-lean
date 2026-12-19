# Alignment loss for positive pairs

For a spherical encoder $f$, a positive pair $(X,Y)$ of law $Q$ and a real exponent $\alpha>0$, the alignment loss in the sign convention of §5 is the expected power of the Euclidean distance between the features:

$$
L_{\mathrm{align}}(f;\alpha)=\mathbb E_{(X,Y)\sim Q}\|f(X)-f(Y)\|_2^\alpha.
$$

## Depends on

- [Positive pairs and spherical encoders](positive-pairs-and-spherical-encoders.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Real power of a real number](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow.md)

## Proof depends on

None.

## Sources

- T. Wang and P. Isola, [*Understanding contrastive representation learning through alignment and uniformity on the hypersphere*](https://proceedings.mlr.press/v119/wang20k.html), ICML 2020, PMLR 119, §4.1.1, p. 9932 (range of $\alpha$); §5, p. 9934 (loss), and Figure 5, p. 9935 (sign).
