# TFP of the efficient roundabout economy

A single sector produces $Y = a\,X^{1-\alpha}L^{\alpha}$ from intermediate goods $X$ and labor $L > 0$, with $a > 0$ and $\alpha \in (0, 1)$. Output is either consumed or used as the intermediate good: $C + X = Y$. Labor $L$ is fixed.

**Theorem.** The efficient allocation, which maximizes $C$, has $X = (1-\alpha)Y$ and $C = \alpha Y$. Its TFP is

$$A = \frac{C}{L} = \alpha\,(1-\alpha)^{\frac{1-\alpha}{\alpha}}\,a^{\frac{1}{\alpha}},$$

so that $\dfrac{d\log A}{d\log a} = \dfrac{1}{\alpha}$.

**Proof.** Consumption is $C(X) = aL^{\alpha}X^{1-\alpha} - X$ for $X \ge 0$. This function is strictly concave on $(0, \infty)$, its derivative tends to $+\infty$ as $X \to 0^+$, and $C(X) \to -\infty$ as $X \to \infty$. So it has a unique maximizer, characterized by

$$(1-\alpha)\,aL^{\alpha}X^{-\alpha} = 1, \qquad\text{that is,}\qquad (1-\alpha)\frac{Y}{X} = 1.$$

Hence $X = (1-\alpha)Y$ and $C = Y - X = \alpha Y$. Substituting $X = (1-\alpha)Y$ into the production function gives $Y = a(1-\alpha)^{1-\alpha}Y^{1-\alpha}L^{\alpha}$. So $Y^{\alpha} = a(1-\alpha)^{1-\alpha}L^{\alpha}$ and $Y = a^{1/\alpha}(1-\alpha)^{(1-\alpha)/\alpha}L$. Then $A = C/L = \alpha Y/L$ gives the formula, and $\log A = \frac1\alpha\log a + \text{const}$. ∎

## Depends on

None.

## Proof depends on

None.

## Sources

- S. Bigio and J. La'O, "Distortions in production networks", *The Quarterly Journal of Economics* 135(4):2187–2253, 2020, <https://doi.org/10.1093/qje/qjaa018>: Section 6.4, the efficient roundabout economy, equations (30)–(31), after Basu (1995) and Jones (2011, 2013). Locators are to the working paper of April 22, 2020, with page numbers as printed. Page 34.
