# Variable input-output multiplier in a roundabout economy

Fix $\omega \in (0, 1)$ and $\theta > 0$ with $\theta \ne 1$, and let $\rho = (\theta - 1)/\theta$, so that $\rho < 1$ and $\rho \ne 0$. A *roundabout economy* has one good and one factor in fixed supply. Gross output is produced from the factor and from the good itself:

$$\frac{y}{\bar y} = A\, F\Bigl(\frac{x}{\bar x}\Bigr), \qquad F(u) = \bigl(\omega + (1 - \omega) u^{\rho}\bigr)^{1/\rho},$$

where $x$ is the good used as an input, the factor is at its steady-state level, and the steady-state normalizing constants satisfy $\bar x = (1 - \omega)\bar y$. Aggregate output is the efficient net output

$$Y(A) = \max_{x > 0} \Bigl(\bar y\, A\, F(x/\bar x) - x\Bigr),$$

and the input-output multiplier is $\xi = \partial \log Y/\partial \log A$.

Assume $\bar y>0$. Let $J\subset(0,\infty)$ be an open interval containing $1$ on which the maximum is attained at a unique point $x(A)>0$ and $Y$ is positive and twice differentiable.

**Theorem.** On $J$, with $s(A) = x(A)/(\bar y A F(x(A)/\bar x))$ the share of gross output used as input:

1. $\xi = 1/(1 - s)$, and $\xi = 1/\omega$ at $A = 1$;
2. $\dfrac{\partial \log \xi}{\partial \log A} = (\xi - 1)(\theta - 1)$;
3. the second derivative of $\log Y$ is

    $$\dfrac{\partial^2 \log Y}{\partial (\log A)^2} = \dfrac{\partial \xi}{\partial \log A} = \xi(\xi - 1)(\theta - 1).$$

## Sources

- D. R. Baqaee and E. Farhi, "The macroeconomic impact of microeconomic shocks: beyond Hulten's theorem", *Econometrica* 87(4):1155–1203, 2019, <https://doi.org/10.3982/ECTA15202>: Section 3.2, the roundabout economy, equation (7) and Proposition 6 (variable IO multiplier). The source's economy is competitive. This page works with the efficient allocation, which the source identifies with the equilibrium because the economy is efficient. Here $\xi = y/c$, the ratio of sales to GDP, as in Definition 2. Locators are to NBER Working Paper 23145, revised September 2018, pp. 20–21.
