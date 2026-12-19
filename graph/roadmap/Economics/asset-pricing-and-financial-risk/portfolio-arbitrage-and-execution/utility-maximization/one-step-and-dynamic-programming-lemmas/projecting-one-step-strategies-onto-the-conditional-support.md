# Projecting one-step strategies onto the conditional support

In the [one-step setting](one-step-utility-maximization-setting.md), for $\xi \in \Xi$ let $\hat\xi(\omega)$ be the orthogonal projection of $\xi(\omega)$ onto $D(\omega)$. Then $\hat\xi \in \Xi$ and

$$E(V(x + \langle \hat\xi, Y \rangle) \mid \mathcal H) = E(V(x + \langle \xi, Y \rangle) \mid \mathcal H)$$

almost surely for every $x$.

## Depends on

- [The one-step utility maximization setting](one-step-utility-maximization-setting.md)

## Proof depends on

- [Measurability of the affine hull of a conditional support](measurability-of-the-affine-hull-of-a-conditional-support.md)
- [Measurability of a projected one-step strategy](measurability-of-a-projected-one-step-strategy.md)
- [Rational-value coding of nondecreasing concave utilities](rational-value-coding-of-nondecreasing-concave-utilities.md)
- [Disintegrating the conditional law of utility and price increment](disintegrating-the-conditional-law-of-utility-and-price-increment.md)

## Expansion


The proof separates measurability of the projected strategy from the conditional-law calculation. The rational-value coding puts the random utility in a Borel state space, and the disintegration writes its joint conditional law with the price increment using the conditional marginal of the increment. That marginal is carried by $D(\omega)$, where $\langle \xi(\omega),y\rangle=\langle\hat\xi(\omega),y\rangle$, so the two utility integrals agree for each fixed starting wealth. The remaining prerequisites are the proof of affine-hull measurability and standalone statements of the measurable-selection, regular conditional probability, and measure decomposition results invoked in Proposition 4.6.

## Sources

- M. Rásonyi and Ł. Stettner, "On utility maximization in discrete-time financial market models", *The Annals of Applied Probability* 15(2):1367–1395, 2005, <https://doi.org/10.1214/105051605000000089>, read from the IMS electronic reprint arXiv:math/0505243v1: Section 4, Proposition 4.6 and its proof, and Remark 4.1.
