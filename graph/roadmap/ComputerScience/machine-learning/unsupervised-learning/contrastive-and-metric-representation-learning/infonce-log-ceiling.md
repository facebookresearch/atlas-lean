# Logarithmic ceiling for InfoNCE

Let $K\ge 1$ and take $K$ independent pairs with common law $P$ on the product of measurable
spaces $\mathcal X$ and $\mathcal Y$. For any measurable critic $f:\mathcal X\times\mathcal Y\to\mathbb R$
with integrable log ratios in the InfoNCE objective,

$$
I_{\mathrm{NCE},K}(P,f)\le \log K.
$$

In particular, if the mutual information of the pair in nats exceeds $\log K$, the objective
is strictly below that mutual information.

## Depends on

- [InfoNCE objective](infonce-objective.md)
- [Real logarithm](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)
- [Mutual information of a joint probability measure](../../../../InformationTheory/entropy-and-mutual-information/conditional-entropy-and-mutual-information/measure-mutual-information.md)
- [Relative entropy of measures](../../../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/kl-div.md)
- [Independent random variables](../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Measurable function](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)

## Proof depends on

- [Monotonicity of the integral of integrable functions](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral-mono.md)
- [Integral of a constant](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral-const.md)

## Sources

- B. Poole, S. Ozair, A. van den Oord, A. A. Alemi and G. Tucker, [*On Variational Bounds of Mutual Information*](https://proceedings.mlr.press/v97/poole19a/poole19a.pdf), ICML 2019, PMLR 97, §2.3, p. 5174, the discussion of the denominator before equation (9) and the ceiling after equation (10).
