# Projecting one-step strategies onto the conditional support

In the [one-step setting](one-step-utility-maximization-setting.md), for $\xi \in \Xi$ let $\hat\xi(\omega)$ be the orthogonal projection of $\xi(\omega)$ onto $D(\omega)$. Then $\hat\xi \in \Xi$ and

$$E(V(x + \langle \hat\xi, Y \rangle) \mid \mathcal H) = E(V(x + \langle \xi, Y \rangle) \mid \mathcal H)$$

almost surely for every $x$.

## Depends on

- [The one-step utility maximization setting](one-step-utility-maximization-setting.md)

## Proof depends on

- [Measurability of the affine hull of a conditional support](measurability-of-the-affine-hull-of-a-conditional-support.md)

## Expansion

A proof must establish: measurability of $\hat\xi$, by the measurable selection theorem of Dellacherie and Meyer (III.44); that $(V, Y)$ is a random element of a Lusin space, with the nondecreasing concave functions identified with a Borel subset of $\mathbb R^{\mathbb N}$ through their values at the rationals (Remark 4.1); the disintegration of its conditional law (Dellacherie and Meyer III.70–73); and the equality, from $\langle \xi, y \rangle = \langle \hat\xi, y \rangle$ for $y$ in $D$, which carries the conditional law of $Y$. The cited results need their own pages. Until these are in place, this page is not ready.

## Sources

- M. Rásonyi and Ł. Stettner, "On utility maximization in discrete-time financial market models", *The Annals of Applied Probability* 15(2):1367–1395, 2005, <https://doi.org/10.1214/105051605000000089>, read from the IMS electronic reprint arXiv:math/0505243v1: Section 4, Proposition 4.6 and its proof, and Remark 4.1.
