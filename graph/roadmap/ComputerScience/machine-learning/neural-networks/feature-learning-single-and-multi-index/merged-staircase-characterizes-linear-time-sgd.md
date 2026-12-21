# Merged-staircase property characterizes linear-sample SGD learnability

Fix an integer $P\ge1$ and a target $h:\{-1,1\}^P\to\mathbb R$. The inputs are uniform sign vectors in dimension $d$ and the target uses $P$ unknown coordinates. In the continuous regime of one-pass batch SGD, strong $O(d)$-SGD-learnability requires the merged-staircase property (MSP): the sets of coordinates with nonzero Fourier coefficients must admit an order in which each set adds at most one new coordinate.

The generic converse in Theorem 9 concerns a different regime. Appendix E uses the discrete definition with a bounded number of steps and batches of size proportional to $d$ at linear sample size. For a family $\mathcal S$ of subsets of $\{1,\ldots,P\}$ satisfying the same ordering condition, the measure on targets is the image of Lebesgue measure on $\mathbb R^{|\mathcal S|}$ under

$$
(\alpha_S)_{S\in\mathcal S}\longmapsto
\left(z\longmapsto\sum_{S\in\mathcal S}\alpha_S\prod_{i\in S}z_i\right).
$$

Here $z\in\{-1,1\}^P$. Theorem 9 concerns almost every target for this measure and an activation agreeing with $(1+x)^L$ for $-1<x<1$, where $L=2^{8P}$, with a smooth bounded extension as in Remark 37. Theorem 38 considers degrees $L\ge2^{8P}$ and coefficients drawn independently and uniformly from $[-1,1]$ for the powers $0$ through $L$.

The training scheme in Appendix E.1 starts the first layer at zero and draws the output weights uniformly on $[-1,1]$. Without regularization, it updates only the first layer for $P$ steps and then only the output weights for a number of steps bounded independently of $d$. The active layer uses a sufficiently small constant step size and the frozen layer has step size zero.

## Depends on

- [Merged-staircase property for sparse multi-index functions](merged-staircase-property.md)
- [Strong SGD learnability with a linear sample budget](strong-sgd-linear-sample-budget.md)

## Proof depends on

- [Continuous dimension-free dynamics for sparse Boolean targets](boolean-dimension-free-dynamics.md)
- [Dimension-free approximation of one-pass batch SGD](boolean-sgd-approximation.md)
- [Continuous SGD learnability and attainable dimension-free risk](continuous-sgd-attainable-risk.md)
- [Risk lower bound outside the merged staircase](merged-staircase-risk-bound.md)

## Expansion

State generic sufficiency for the discrete two-phase training scheme of Theorems 9 and 38 with a sourced sample-count convention reconciling the required number of full batches with Definition 22.

## Sources

- E. Abbe, E. Boix-Adserà, and T. Misiakiewicz, *The merged-staircase property: a necessary and nearly sufficient condition for SGD learning of sparse functions on two-layer neural networks*, Proceedings of the 35th Conference on Learning Theory (COLT 2022), PMLR 178, 4782–4887, Sections 1.1 and 3, Theorems 6 and 7, Section 4, Definition 8 and Theorem 9 with footnote 4, Appendix C, Definition 22, and Appendix E, Theorem 36, Remark 37, Theorem 38 and Section E.1. <https://proceedings.mlr.press/v178/abbe22a.html>
