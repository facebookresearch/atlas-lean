# Variable input-output multiplier in a roundabout economy

Fix $\omega \in (0, 1)$ and $\theta > 0$ with $\theta \ne 1$, and let $\rho = (\theta - 1)/\theta$, so that $\rho < 1$ and $\rho \ne 0$. A *roundabout economy* has one good and one factor in fixed supply. Gross output is produced from the factor and from the good itself:

$$\frac{y}{\bar y} = A\, F\Bigl(\frac{x}{\bar x}\Bigr), \qquad F(u) = \bigl(\omega + (1 - \omega) u^{\rho}\bigr)^{1/\rho},$$

where $x$ is the good used as an input, the factor is at its steady-state level, and the steady-state normalizing constants satisfy $\bar x = (1 - \omega)\bar y$, so that $u = 1$ is optimal at $A = 1$. Aggregate output is the efficient net output

$$Y(A) = \max_{x > 0} \Bigl(\bar y\, A\, F(x/\bar x) - x\Bigr),$$

and the input-output multiplier is $\xi = \partial \log Y/\partial \log A$.

Let $J$ be an open interval of technologies containing $1$ on which the maximum is attained at a unique point $x(A)$ and $Y$ is twice differentiable.

**Theorem.** On $J$, with $s(A) = x(A)/(\bar y A F(x(A)/\bar x))$ the share of gross output used as input:

1. $\xi = 1/(1 - s)$, and $\xi = 1/\omega$ at $A = 1$;
2. $\dfrac{\partial \log \xi}{\partial \log A} = (\xi - 1)(\theta - 1)$;
3. the second derivative of $\log Y$ is

    $$\dfrac{\partial^2 \log Y}{\partial (\log A)^2} = \dfrac{\partial \xi}{\partial \log A} = \xi(\xi - 1)(\theta - 1).$$

**Proof.**

- *Monotone marginal product.* For $u > 0$ let $\sigma(u) = (1-\omega)u^\rho/(\omega + (1-\omega)u^\rho) \in (0, 1)$. Then $\frac{d \log F}{d \log u} = \sigma(u)$ and $F'(u) = (1 - \omega)\, G(u)$ with $G(u) = u^{\rho - 1} F(u)^{1 - \rho}$. Since

    $$\frac{d \log G}{d \log u} = (\rho - 1) + (1 - \rho)\sigma = -(1 - \rho)(1 - \sigma) < 0,$$

    $G$ is continuous and strictly decreasing on $(0, \infty)$, with $G(1) = 1$.

- *Maximizer.* Writing $x = \bar x u$, the objective is $\bar y\,(A F(u) - (1 - \omega) u)$, whose derivative in $u$ is $(1 - \omega)\bar y\,(A G(u) - 1)$. This is strictly decreasing in $u$. Let $J$ be the image of $u \mapsto 1/G(u)$, an open interval containing $1$. For $A \in J$ the derivative vanishes at exactly one point $u(A) = G^{-1}(1/A)$, where the objective attains its maximum. Since $G$ is smooth with nonzero derivative, $u(A)$ is smooth, by the inverse function theorem.
- *First derivative.* $Y(A) = \bar y\,(A F(u(A)) - (1 - \omega) u(A))$. By the first-order condition, $\frac{dY}{dA} = \bar y F(u(A))$, so

    $$\xi = \frac{\bar y A F(u)}{\bar y A F(u) - (1-\omega)\bar y u} = \frac{1}{1 - s}, \qquad s = \frac{(1 - \omega) u}{A F(u)}.$$

    The first-order condition $A = 1/G(u) = u^{1-\rho}F(u)^{\rho - 1}$ gives $A F(u) = u^{1-\rho} F(u)^{\rho}$. Hence $s = (1-\omega)u^\rho/F(u)^\rho = \sigma(u)$. At $A = 1$, $u = 1$ and $s = 1 - \omega$, so $\xi = 1/\omega$.

- *Elasticities.* $\frac{d \log s}{d \log u} = \rho(1 - s)$ and

    $$\frac{d \log A}{d \log u} = (1 - \rho) - (1 - \rho)s = (1 - \rho)(1 - s) > 0$$

    along $u(A)$. Hence

    $$\frac{\partial \log s}{\partial \log A} = \frac{\rho}{1 - \rho} = \theta - 1, \qquad \frac{\partial \log \xi}{\partial \log A} = \frac{s}{1 - s}\,\frac{\partial \log s}{\partial \log A} = (\xi - 1)(\theta - 1),$$

    using $s/(1-s) = \xi - 1$. Finally,

    $$\partial^2 \log Y/\partial (\log A)^2 = \partial \xi/\partial \log A = \xi\, \partial \log \xi/\partial \log A.$$

    ∎

## Depends on

None.

## Proof depends on

None.

## Sources

- D. R. Baqaee and E. Farhi, "The macroeconomic impact of microeconomic shocks: beyond Hulten's theorem", *Econometrica* 87(4):1155–1203, 2019, <https://doi.org/10.3982/ECTA15202>: Section 3.2, the roundabout economy, equation (7) and Proposition 6 (variable IO multiplier). The source's economy is competitive. This page works with the efficient allocation, which the source identifies with the equilibrium because the economy is efficient. Here $\xi = y/c$, the ratio of sales to GDP, as in Definition 2. Locators are to NBER Working Paper 23145, revised September 2018, pp. 20–21.
