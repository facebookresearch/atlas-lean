# Convexity of the high-quality share in income

In the [Fajgelbaum–Grossman–Helpman model](nested-logit-quality-model.md) with two quality levels $Q = \{L, H\}$, $0 < L < H$, fix any prices and let $\rho_H(y)$ and $\rho_L(y) = 1 - \rho_H(y)$ be the fractions of consumers with income $y \in \mathbb R$ who buy quality $H$ and $L$, as in [share of a quality rises with income above the average quality](quality-share-rises-with-income.md).

**Theorem.** $\rho_H$ is twice differentiable on $\mathbb R$ and

$$\rho_H''(y) = (H - L)^2\,\rho_H(y)\,\rho_L(y)\,\bigl(\rho_L(y) - \rho_H(y)\bigr).$$

So $\rho_H''(y) > 0$ if and only if $\rho_L(y) > \rho_H(y)$, and $\rho_H$ is strictly convex on any interval on which $\rho_L > \rho_H$.

**Proof.** By part 1 of [share of a quality rises with income above the average quality](quality-share-rises-with-income.md), $\rho_H' = \rho_H(H - q_a)$ with $q_a = H\rho_H + L\rho_L$, so $H - q_a = (H - L)\rho_L$ and $\rho_H' = (H - L)\rho_H\rho_L = (H - L)(\rho_H - \rho_H^2)$. This is a polynomial in the differentiable function $\rho_H$, so

$$\rho_H'' = (H - L)(1 - 2\rho_H)\rho_H' = (H - L)^2\rho_H\rho_L(\rho_L - \rho_H),$$

using $1 - 2\rho_H = \rho_L - \rho_H$. Since $\rho_H, \rho_L > 0$, the sign of $\rho_H''$ is that of $\rho_L - \rho_H$. A function whose second derivative is positive on an interval is strictly convex there, because its derivative is strictly increasing there.

## Depends on

- [Share of a quality rises with income above the average quality](quality-share-rises-with-income.md)

## Proof depends on

- [Share of a quality rises with income above the average quality](quality-share-rises-with-income.md)
- [Mean value theorem](../../../Analysis/real-functions/differential-calculus/mean-value-theorem.md)

## Sources

- P. Fajgelbaum, G. M. Grossman and E. Helpman, "Income distribution, product quality, and international trade", *Journal of Political Economy* 119(4):721–765, 2011, <https://doi.org/10.1086/662628>: Appendix B.3, p. 759 ("$r_H''(y) = r_H(y)[H - q_a(y)](H - L)[r_L(y) - r_H(y)]$. Therefore, $r_H''(y) > 0$ if and only if $r_L(y) > r_H(y)$"), and the condition stated for a poor economy on p. 734 and in Proposition 2(iii) on p. 740. The source's formula equals the one above, because $H - q_a = (H - L)\rho_L$. The published p. 734 says that, when a majority of every income class buys low quality, "the relative demand for high-quality goods is a concave function of $y$"; Appendix B.3 proves convexity of $r_H$ under that condition, and this page states the convexity. Read in the published version.
