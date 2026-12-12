# Regulation under Cost and Benefit Uncertainty

This page fixes the model of Weitzman (1974) in which a regulator chooses an instrument before learning the costs and benefits of the regulated activity.

## Model

A regulated quantity $q \in \mathbb{R}$ yields social benefit $B(q, \theta)$ and costs the regulated firms $C(q, \eta)$, where $\theta$ and $\eta$ are random variables whose values the regulator does not observe when choosing the instrument. In the quadratic form of the model there are constants $\hat q$, $b_1$, $c_1$, $b_2 > 0$, $c_2 > 0$ and random variables $\alpha$, $\beta$, $a_0$, $b_0$, all with finite second moments, with $\mathbb{E}[\alpha] = \mathbb{E}[\beta] = 0$ and $\mathbb{E}[\alpha^2] = \sigma^2$, such that

$$
B(q, \theta) = b_0 + (b_1 + \beta)(q - \hat q) - \frac{b_2}{2} (q - \hat q)^2,
$$

$$
C(q, \eta) = a_0 + (c_1 + \alpha)(q - \hat q) + \frac{c_2}{2} (q - \hat q)^2.
$$

The benefit is concave in $q$ and the cost is convex; $\beta$ and $b_0$ are determined by $\theta$, $\alpha$ and $a_0$ by $\eta$; $\beta$ shifts marginal benefit and $\alpha$ shifts marginal cost. The point $\hat q$ is taken where expected marginal benefit equals expected marginal cost, so $b_1 = c_1$.

## Instruments

- **Quantity instrument.** The regulator fixes the quantity $q$ before $\theta, \eta$ are realized. Its expected net benefit is $\mathbb{E}[B(q, \theta) - C(q, \eta)]$.
- **Price instrument.** The regulator announces a unit price $p$. After $\eta$ is realized, firms choose the quantity $h(p, \eta)$ that maximizes $p q - C(q, \eta)$, so marginal cost equals $p$:

    $$
    c_1 + \alpha + c_2 \big(h(p, \eta) - \hat q\big) = p.
    $$

    Its expected net benefit is $\mathbb{E}[B(h(p, \eta), \theta) - C(h(p, \eta), \eta)]$.

The *comparative advantage of prices over quantities* is the optimal expected net benefit under the price instrument minus that under the quantity instrument, written $\Delta$.

## Depends on

- [Social Welfare](../pigouvian-taxes/social-welfare.md)

## Sources

- Martin L. Weitzman, "Prices vs. Quantities", *The Review of Economic Studies* 41(4):477–491, 1974, [doi:10.2307/2296698](https://doi.org/10.2307/2296698).
