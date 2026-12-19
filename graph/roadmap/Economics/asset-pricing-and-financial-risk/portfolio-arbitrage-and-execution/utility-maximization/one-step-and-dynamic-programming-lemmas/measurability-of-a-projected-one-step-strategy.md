# Measurability of a projected one-step strategy

**Lemma (Rásonyi–Stettner, proof of Proposition 4.6).** In the [one-step utility maximization setting](one-step-utility-maximization-setting.md), let $\xi:\Omega\to\mathbb R^d$ be measurable with respect to the conditioning $\sigma$-algebra $\mathcal H$. Let $D(\omega)$ be the affine hull of the support of the conditional law of the price increment $Y$ given $\mathcal H$, and suppose it is a linear subspace almost surely. The orthogonal projection of $\xi(\omega)$ onto $D(\omega)$ has an $\mathcal H$-measurable version.

## Proof

The proof of Proposition 4.6 uses measurable selection to obtain $\mathcal H$-measurable vectors $\sigma_1(\omega),\ldots,\sigma_d(\omega)$ that span $D(\omega)$ almost surely. At each state where they span the subspace, the conditions

$$z\in D(\omega),\qquad \langle\xi(\omega)-z,\sigma_i(\omega)\rangle=0\quad(1\le i\le d)$$

characterize the projection: the residual is orthogonal to the spanning vectors, hence to the whole subspace. The proof applies measurable selection again to this singleton-valued graph to obtain a measurable projection.

## Depends on

- [The one-step utility maximization setting](one-step-utility-maximization-setting.md)

## Proof depends on

- [Measurability of the affine hull of a conditional support](measurability-of-the-affine-hull-of-a-conditional-support.md)

## Sources

- M. Rásonyi and Ł. Stettner, “On utility maximization in discrete-time financial market models”, *The Annals of Applied Probability* 15(2):1367–1395, 2005, <https://doi.org/10.1214/105051605000000089>, IMS electronic reprint arXiv:math/0505243v1, Section 4, proof of Proposition 4.6, first paragraph (reprint p. 11).
