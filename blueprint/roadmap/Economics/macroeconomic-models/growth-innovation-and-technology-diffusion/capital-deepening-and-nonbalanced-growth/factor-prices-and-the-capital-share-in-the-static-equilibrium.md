# Factor prices and the capital share in the static equilibrium

In the [two-sector economy with different capital intensities](two-sector-economy-with-different-capital-intensities.md), let $\kappa$ and $\lambda$ be the
static-equilibrium shares of capital and labour in sector 1, as in [reallocation of capital across sectors](reallocation-of-capital-across-sectors.md).
Let $w$ and $R$ be the wage and rental rate, equal to the marginal products of maximized output, and $\sigma_K = RK/Y$ the capital share. Then

$$\frac wR = \frac{\alpha_1}{1 - \alpha_1}\cdot\frac{\kappa K}{\lambda L},\qquad \sigma_K = \gamma(1 - \alpha_1)\Bigl(\frac{Y}{Y_1}\Bigr)^{(1-\varepsilon)/\varepsilon}\kappa^{-1},$$

and, writing $D = 1 + (1 - \varepsilon)\Delta(\kappa - \lambda) > 0$,

$$\frac{d\ln(w/R)}{d\ln K} = -\frac{d\ln(w/R)}{d\ln L} = \frac1D > 0,\qquad \frac{d\ln(w/R)}{d\ln M_2} = -\frac{d\ln(w/R)}{d\ln M_1} = -\frac{(1 - \varepsilon)(\kappa - \lambda)}{D},$$

$$\frac{d\ln\sigma_K}{d\ln K} = -\frac{d\ln\sigma_K}{d\ln L} = -\frac{(1 - \varepsilon)\Delta^2(1 - \kappa)\kappa}{(1 - \alpha_1 + \Delta\kappa)D},\qquad \frac{d\ln\sigma_K}{d\ln M_2} = -\frac{d\ln\sigma_K}{d\ln M_1} = -\frac{\Delta(1 - \varepsilon)(1 - \kappa)\kappa}{(1 - \alpha_1 + \Delta\kappa)D} .$$

Since $\lambda > \kappa$ when $\Delta > 0$:

- the capital share falls with capital deepening if and only if $\varepsilon < 1$;
- the capital share falls with technical progress in the capital-intensive sector if and only if $\Delta(1 - \varepsilon) > 0$;
- $w/R$ rises with that progress if and only if $\Delta(1 - \varepsilon) > 0$.

*Proof.*

*Factor prices.* At the static optimum marginal products are equal across sectors, so $w = \gamma\alpha_1(Y/Y_1)^{1/\varepsilon}Y_1/L_1$ and
$R = \gamma(1 - \alpha_1)(Y/Y_1)^{1/\varepsilon}Y_1/K_1$. Their ratio and $RK/Y$ give the two displayed formulas. Equal ratios $w/R$ in the two sectors give

$$\frac{\lambda}{1 - \lambda} = \frac{\alpha_1(1 - \alpha_2)}{\alpha_2(1 - \alpha_1)}\cdot\frac{\kappa}{1 - \kappa},$$

so $\lambda > \kappa$ when $\alpha_1 > \alpha_2$, and $d\ln\lambda/d\ln\kappa = (1 - \lambda)/(1 - \kappa)$.
So $\Delta(\kappa - \lambda) \le 0$. If $\varepsilon \ge 1$ then $D \ge 1$; if $\varepsilon < 1$ then $(1 - \varepsilon)|\Delta||\kappa - \lambda| < 1$, since each factor is below one. Hence $D > 0$.

*Capital share.* Factor payments in sector $i$ are $RK_i = (1 - \alpha_i)p_iY_i$, and $Y = p_1Y_1 + p_2Y_2$. Hence

$$\frac{Y}{RK} = \frac{\kappa}{1 - \alpha_1} + \frac{1 - \kappa}{1 - \alpha_2},$$

so $\sigma_K = (1 - \alpha_1)(1 - \alpha_2)/(1 - \alpha_1 + \Delta\kappa)$. It follows that $d\ln\sigma_K/d\ln\kappa = -\Delta\kappa/(1 - \alpha_1 + \Delta\kappa)$.

*Elasticities.*

- $\ln(w/R) = \text{const} + \ln\kappa - \ln\lambda + \ln K - \ln L$, and

    $$\frac{d(\ln\kappa - \ln\lambda)}{d\ln\kappa} = 1 - \frac{1 - \lambda}{1 - \kappa} = \frac{\lambda - \kappa}{1 - \kappa} .$$

- With $d\ln\kappa/d\ln K = (1 - \varepsilon)\Delta(1 - \kappa)/D$ from the linked page, the $K$-elasticity of $w/R$ is $1 + (1 - \varepsilon)\Delta(\lambda - \kappa)/D = 1/D$.
- With $d\ln\kappa/d\ln M_2 = (1 - \varepsilon)(1 - \kappa)/D$, the $M_2$-elasticity of $w/R$ is $(1 - \varepsilon)(\lambda - \kappa)/D$.
- Multiplying the same elasticities of $\kappa$ by $d\ln\sigma_K/d\ln\kappa$ gives the elasticities of $\sigma_K$.
- The $L$- and $M_1$-elasticities follow from the symmetries on the linked page.

The signs follow from $D > 0$ and $\lambda > \kappa$. $\square$

The source states these as its equations (19)–(22) and Proposition 2. The proof is this page's own. The formulas
were checked against a direct numerical solution of the static problem on 400 random parameter sets, with $\sigma_K$ also checked as the elasticity of
maximized output with respect to $K$.

## Depends on

- [Reallocation of capital across sectors](reallocation-of-capital-across-sectors.md)

## Proof depends on

None.

## Sources

- D. Acemoglu and V. Guerrieri, "Capital deepening and nonbalanced economic growth", *Journal of Political Economy* 116(3):467–498, 2008, <https://doi.org/10.1086/589523>, Section II.C, equations (19)–(24) and Proposition 2 with its proof (printed pp.476–477).
