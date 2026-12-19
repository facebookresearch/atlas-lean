# Dilation formula for the affine hull of a conditional support

**Lemma (Rásonyi and Stettner, proof of Proposition A.1).** Let $(\Omega,\mathcal F,P)$ be a probability space and let $\mathcal H\subseteq\mathcal F$ be a sub-$\sigma$-algebra containing the $P$-null sets. Let $\mu(\cdot,\omega)$ be a regular conditional distribution of an $\mathbb R^d$-valued random variable given $\mathcal H$. Write $D(\omega)$ for the affine hull of its support and $Z(\omega)$ for the closed convex hull of that support. If $\nu:\Omega\to\mathbb R^d$ is $\mathcal H$-measurable and $\nu(\omega)\in Z(\omega)$ for every $\omega$, then for every $\omega$,

$$D(\omega)=\bigcup_{n=1}^{\infty}\{\nu(\omega)+n(z-z'):z,z'\in Z(\omega)\}.$$

## Depends on

- [Regular conditional distribution (kernel form)](../../../../../Probability/foundations/regular-conditional-distributions/is-regular-conditional-distribution.md)

## Sources

- M. Rásonyi and Ł. Stettner, “On utility maximization in discrete-time financial market models,” *The Annals of Applied Probability* 15(2):1367–1395, 2005, <https://doi.org/10.1214/105051605000000089>, IMS electronic reprint arXiv:math/0505243v1, Appendix, p. 28, final displayed identity in the proof of Proposition A.1.
