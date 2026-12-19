# Measurability of the affine hull of a conditional support

Let $\mathcal H \subseteq \mathcal F$ be a σ-algebra containing the $P$-null sets, $Y$ an $\mathbb R^d$-valued random variable, $\mu(\cdot, \omega)$ a regular conditional distribution of $Y$ given $\mathcal H$, and $D(\omega)$ the smallest affine subspace of $\mathbb R^d$ containing the support of $\mu(\cdot, \omega)$. Then $D$ is an $\mathcal H$-measurable random affine subspace:

$$\{(\omega, x) : x \in D(\omega)\} \in \mathcal H \otimes \mathcal B(\mathbb R^d).$$

## Depends on

- [Regular conditional distribution (kernel form)](../../../../../Probability/foundations/regular-conditional-distributions/is-regular-conditional-distribution.md)

## Proof depends on

- [Regular conditional distribution (kernel form)](../../../../../Probability/foundations/regular-conditional-distributions/is-regular-conditional-distribution.md)
- [Conditional-support graph via null basic open sets](conditional-support-graph-via-null-basic-open-sets.md)
- [Measurability of the closed convex hull of a conditional support](measurability-of-the-closed-convex-hull-of-a-conditional-support.md)
- [Dilation formula for the affine hull of a conditional support](dilation-formula-for-the-affine-hull-of-a-conditional-support.md)

## Expansion

The support-graph formula identifies the complement as a countable union of measurable rectangles. The closed-convex-hull lemma records the next measurability conclusion, and the dilation formula identifies the affine hull pointwise. Castaing and Valadier's Theorems III.22 (p. 74) and III.40 (p. 87) still need dedicated pages for the dense measurable selections and the closed-convex-hull step. The final step must also justify joint measurability of the translated dilation union.

## Sources

- M. Rásonyi and Ł. Stettner, "On utility maximization in discrete-time financial market models", *The Annals of Applied Probability* 15(2):1367–1395, 2005, <https://doi.org/10.1214/105051605000000089>, read from the IMS electronic reprint arXiv:math/0505243v1: Appendix, Proposition A.1 and its proof.
