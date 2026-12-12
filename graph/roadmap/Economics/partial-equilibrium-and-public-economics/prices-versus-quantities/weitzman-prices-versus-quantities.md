# Weitzman's Prices versus Quantities Theorem

Weitzman (1974) compared the two ways a regulator can control an activity whose costs and benefits are uncertain: fixing the quantity or fixing a price and letting firms choose the quantity. In the quadratic model, the expected advantage of the price instrument depends only on the curvatures of the benefit and cost functions, the variance of the cost shock and its covariance with the benefit shock. With uncorrelated shocks, prices are better exactly when marginal cost is steeper than marginal benefit.

## Statement

In the quadratic model of [Regulation under Cost and Benefit Uncertainty](regulation-under-cost-and-benefit-uncertainty.md), with curvatures $b_2, c_2 > 0$, cost-shock variance $\sigma^2 = \mathbb{E}[\alpha^2]$ and $b_1 = c_1$:

1. The optimal quantity instrument is $q = \hat q$, and the optimal price instrument is $p = c_1$.
2. The comparative advantage of prices over quantities is

    $$
    \Delta = \frac{\sigma^2 (c_2 - b_2)}{2 c_2^2} - \frac{\mathbb{E}[\alpha \beta]}{c_2}.
    $$

3. In particular, if $\mathbb{E}[\alpha \beta] = 0$ and $\sigma^2 > 0$, the price instrument yields strictly higher expected net benefit than the quantity instrument if and only if $c_2 > b_2$, and the two are equally good when $c_2 = b_2$.

In terms of the benefit and cost functions, the curvatures are $b_2 = -B''$ and $c_2 = C''$, where primes denote derivatives with respect to $q$.

## Depends on

- [Regulation under Cost and Benefit Uncertainty](regulation-under-cost-and-benefit-uncertainty.md)

## Proof depends on

- [Regulation under Cost and Benefit Uncertainty](regulation-under-cost-and-benefit-uncertainty.md)

## Expansion

**Proof sketch.** Write $d = q - \hat q$. Since $b_1 = c_1$, the realized net benefit at quantity $q$ is

$$
B(q, \theta) - C(q, \eta) = (b_0 - a_0) + (\beta - \alpha) d - \frac{b_2 + c_2}{2} d^2.
$$

Under the quantity instrument $d$ is a constant, and since $\mathbb{E}[\alpha] = \mathbb{E}[\beta] = 0$ the expected net benefit is $\mathbb{E}[b_0 - a_0] - \tfrac{b_2 + c_2}{2} d^2$, maximized at $d = 0$ with value $\mathbb{E}[b_0 - a_0]$.

Under the price instrument, the firms' condition gives $d = m - \alpha / c_2$ with $m = (p - c_1) / c_2$. Then $\mathbb{E}[(\beta - \alpha) d] = (\sigma^2 - \mathbb{E}[\alpha \beta]) / c_2$ and $\mathbb{E}[d^2] = m^2 + \sigma^2 / c_2^2$, so the expected net benefit is

$$
\mathbb{E}[b_0 - a_0] + \frac{\sigma^2 - \mathbb{E}[\alpha \beta]}{c_2} - \frac{b_2 + c_2}{2} \left(m^2 + \frac{\sigma^2}{c_2^2}\right).
$$

This is maximized at $m = 0$, that is $p = c_1$, with value $\mathbb{E}[b_0 - a_0] + \sigma^2 (c_2 - b_2) / (2 c_2^2) - \mathbb{E}[\alpha \beta] / c_2$. Subtracting the optimal quantity value gives the formula for $\Delta$, and part 3 follows by reading off its sign.

## Sources

- Martin L. Weitzman, "Prices vs. Quantities", *The Review of Economic Studies* 41(4):477–491, 1974, [doi:10.2307/2296698](https://doi.org/10.2307/2296698).
