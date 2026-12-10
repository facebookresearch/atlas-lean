# Extinction in a two-stage lineage SDE

This page concerns a stochastic two-stage model of stem cells and mature cells with multiplicative environmental noise. It asks what happens to both populations when the noise on the stem cells is large compared with their net self-renewal rate.

**Model.** Let $\xi_1(t)$ be the density of undifferentiated (stem) cells and $\xi_2(t)$ that of mature cells. Stem cells proliferate at rate $p > 0$; a fraction $a/(1 + k\xi_2)$ of their progeny self-renews, with maximal self-renewal fraction $a \in [0, 1]$ and feedback strength $k > 0$ from mature cells; the rest differentiate. Mature cells die at rate $\mu > 0$. With environmental noise acting multiplicatively and independently on each population, the Itô system is

$$d\xi_1 = \Big(\frac{2a}{1 + k\xi_2} - 1\Big) p\, \xi_1\, dt + \alpha_1 \xi_1\, dW_{1,t},$$

$$d\xi_2 = \Big(2\Big(1 - \frac{a}{1 + k\xi_2}\Big) p\, \xi_1 - \mu \xi_2\Big) dt + \alpha_2 \xi_2\, dW_{2,t},$$

with $\alpha_1, \alpha_2 > 0$, independent Wiener processes $W_1, W_2$, and positive initial data. Solutions exist, are unique and stay in $(0, \infty)^2$.

**Proposition.** If $(2a - 1)p - \alpha_1^2/2 < 0$, then $\xi_1(t) \to 0$ almost surely, and then $\xi_2(t) \to 0$ almost surely as $t \to \infty$.

## Expansion

At low mature-cell density the stem cells grow geometrically with rate $(2a - 1)p$, and multiplicative noise lowers the almost-sure growth rate of $\ln \xi_1$ by $\alpha_1^2/2$ (Itô correction), giving the threshold. Below the threshold, the one-dimensional comparison for $\ln \xi_1$ and the scale-function test for one-dimensional diffusions show extinction of stem cells, after which the mature population decays because its only source is $\xi_1$.

## Sources

- P. R. Paździorek, "Mathematical model of stem cell differentiation and tissue regeneration with stochastic noise", Bulletin of Mathematical Biology 76 (2014) 1642–1669, remark after Proposition 1 (section Analytical Results) and Appendix, "Approximation Theorem for One Dimensional Itô Stochastic Differential Equation", Eq. (45), <https://doi.org/10.1007/s11538-014-9971-5> (PMC4139598).
