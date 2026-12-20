# Measurability of the affine hull of a conditional support

Let $\mathcal H \subseteq \mathcal F$ be a σ-algebra containing the $P$-null sets, $Y$ an $\mathbb R^d$-valued random variable, $\mu(\cdot, \omega)$ a regular conditional distribution of $Y$ given $\mathcal H$, and $D(\omega)$ the smallest affine subspace of $\mathbb R^d$ containing the support of $\mu(\cdot, \omega)$. Then $D$ is an $\mathcal H$-measurable random affine subspace:

$$\{(\omega, x) : x \in D(\omega)\} \in \mathcal H \otimes \mathcal B(\mathbb R^d).$$

## Depends on

- [Regular conditional distribution (kernel form)](../../../../../Probability/foundations/conditional-expectation-and-conditioning/regular-conditional-distributions/is-regular-conditional-distribution.md)

## Proof depends on

- [Regular conditional distribution (kernel form)](../../../../../Probability/foundations/conditional-expectation-and-conditioning/regular-conditional-distributions/is-regular-conditional-distribution.md)

## Expansion

A proof must establish: the complement of the support is the union of the basic open sets $G$ with $\mu(G, \omega) = 0$, so the support is a random closed set; a dense sequence of measurable selections (Castaing and Valadier, *Convex Analysis and Measurable Multifunctions*, Theorem III.22) makes its closed convex hull a random set (Theorem III.40 there); and for a measurable selection $\nu$ of the hull, $D = \bigcup_n n(Z - Z) + \nu$. The cited theorems need their own pages, linked here. Until these are in place, this page is not ready.

## Sources

- M. Rásonyi and Ł. Stettner, "On utility maximization in discrete-time financial market models", *The Annals of Applied Probability* 15(2):1367–1395, 2005, <https://doi.org/10.1214/105051605000000089>, read from the IMS electronic reprint arXiv:math/0505243v1: Appendix, Proposition A.1 and its proof.
