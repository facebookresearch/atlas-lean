# Disintegrating the conditional law of utility and price increment

**Lemma (Rásonyi–Stettner, proof of Proposition 4.6).** In the [one-step utility maximization setting](one-step-utility-maximization-setting.md), let $V$ be the random utility, taking values in the space $\mathcal V$ of finite-valued, nondecreasing concave functions on $\mathbb R$ with the Borel structure from rational-value coding. Let $Y$ be the $\mathbb R^d$-valued price increment. Write $R_\omega$ for a regular conditional law of $(V,Y)$ given $\mathcal H$, and $X_\omega$ for its marginal on $\mathbb R^d$. For a fixed $\omega$ at which $R_\omega$ is a probability measure, there is a probability kernel $Q_\omega$ from $\mathbb R^d$ to $\mathcal V$ such that

$$R_\omega(dv,dy)=Q_\omega(dv\mid y)X_\omega(dy).$$

Thus $Q_\omega(\cdot\mid y)$ is a probability measure on $\mathcal V$ for each $y$, and its value on each Borel subset of $\mathcal V$ is Borel measurable in $y$. The decomposition is at a fixed state; it does not assert joint measurability of the chosen kernels in $(\omega,y)$.

## Depends on

- [The one-step utility maximization setting](one-step-utility-maximization-setting.md)
- [Rational-value coding of nondecreasing concave utilities](rational-value-coding-of-nondecreasing-concave-utilities.md)

## Sources

- M. Rásonyi and Ł. Stettner, “On utility maximization in discrete-time financial market models”, *The Annals of Applied Probability* 15(2):1367–1395, 2005, <https://doi.org/10.1214/105051605000000089>, IMS electronic reprint arXiv:math/0505243v1, Section 4, proof of Proposition 4.6, the conditional-law decomposition citing Dellacherie and Meyer III.70–73 (reprint pp. 11–12).
