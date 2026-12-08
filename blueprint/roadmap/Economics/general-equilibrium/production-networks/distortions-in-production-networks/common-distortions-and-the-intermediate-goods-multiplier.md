# Common distortions and the intermediate-goods multiplier

Under the hypotheses of [efficiency and labor wedges](efficiency-and-labor-wedges.md), consider a common distortion $\varphi_i = \bar\varphi$ for all $i$, and a common productivity $a_i = \bar a$ for all $i$, near the efficient steady state.

**Theorem.**

1. To first order around the efficient steady state,

    $$\frac{d\log\Lambda}{d\log\bar\varphi} = \frac{d\log A}{d\log\bar a} = \sum_i\lambda_i,$$

    the ratio of gross sales to GDP at the efficient steady state.

2. In the Cobb–Douglas economy of [Cobb–Douglas aggregation with distortions](cobb-douglas-aggregation-with-distortions.md), this common value is

    $$v^{\top}\mathcal L\,\mathbf 1 = v^{\top}[I - \operatorname{diag}(\mathbf 1 - \alpha)G]^{-1}\mathbf 1.$$

    With a single sector, $v = G = 1$, it is $1/\alpha$.

**Proof.**

1. By the chain rule,

    $$d\log\Lambda/d\log\bar\varphi = \sum_i\partial\log\Lambda/\partial\log\varphi_i$$

    and $d\log A/d\log\bar a = \sum_i\partial\log A/\partial\log a_i$. By [efficiency and labor wedges](efficiency-and-labor-wedges.md), each term is $\lambda_i$. Since $\lambda_i = p_iy_i/C$, $\sum_i\lambda_i$ is gross sales over GDP.

2. By [Cobb–Douglas aggregation with distortions](cobb-douglas-aggregation-with-distortions.md), $\lambda_i = \beta_i$ with $\beta^{\top} = v^{\top}\mathcal L$, so $\sum_i\lambda_i = v^{\top}\mathcal L\mathbf 1$. With one sector, $\mathcal L = (1 - (1-\alpha))^{-1} = 1/\alpha$. ∎

In the one-sector case this agrees with the multiplier of the [TFP of the efficient roundabout economy](tfp-of-the-efficient-roundabout-economy.md).

## Depends on

- [Efficiency and labor wedges](efficiency-and-labor-wedges.md)

## Proof depends on

- [Efficiency and labor wedges](efficiency-and-labor-wedges.md)
- [Cobb–Douglas aggregation with distortions](cobb-douglas-aggregation-with-distortions.md)

## Sources

- S. Bigio and J. La'O, "Distortions in production networks", *The Quarterly Journal of Economics* 135(4):2187–2253, 2020, <https://doi.org/10.1093/qje/qjaa018>: Section 6.4, the distorted roundabout economy and equations (32)–(35). Locators are to the working paper of April 22, 2020, with page numbers as printed. Pages 35–36.
