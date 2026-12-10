# Aggregate constant returns to scale in the Rossi-Hansberg–Wright model

In the [Rossi-Hansberg–Wright urban growth model](urban-growth-model.md), fix an industry $j$ and a date $t$ and drop both indices. Let the industry have physical capital $K > 0$, human capital $H > 0$, workers $N > 0$ who each work a fraction $u \in (0, 1]$ of their time, and productivity shock $A > 0$, and let it be organized in $\mu > 0$ identical cities, each with capital $K/\mu$, human capital $H/\mu$ and $N/\mu$ workers. Write $s = \gamma + \epsilon$ for the sum of the external-effect elasticities, and assume $0 < s < 1/2$.

**Theorem.**

1. Industry output is $Y(\mu) = Y_0\,\mu^{-s}$ with $Y_0 = AK^{\beta}H^{\alpha+\gamma}N^{1-\alpha-\beta+\epsilon}$ $u^{1-\alpha-\beta}$, and total commuting costs are $bN^{3/2}\mu^{-1/2}$.
2. Output net of commuting costs, $Y(\mu) - bN^{3/2}\mu^{-1/2}$, is maximized at $\mu^* > 0$, which satisfies

    $$\mu^* = \Bigl[\frac{2s}{b}\frac{Y}{N}\Bigr]^{-2}N, \qquad bN^{3/2}(\mu^*)^{-1/2} = 2sY, \qquad Y = Y(\mu^*),$$

    so total commuting costs at the optimal number of cities are a share $2s$ of output.

3. At $\mu^*$, net output is

    $$\hat Y = F\hat A\,H^{\hat\alpha}K^{\hat\beta}N^{1-\hat\alpha-\hat\beta}u^{\hat\phi}, \qquad F = (1 - 2s)\Bigl[\frac{2s}{b}\Bigr]^{2s/(1-2s)},$$

    with $\hat A = A^{1/(1-2s)}$, $\hat\alpha = (\alpha + \gamma)/(1 - 2s)$, $\hat\beta = \beta/(1 - 2s)$ and $\hat\phi = (1 - \alpha - \beta)/(1 - 2s)$.

4. Consequently, for fixed $A$ and $u$, both industry output $Y$ and net output $\hat Y$ at the optimal number of cities are homogeneous of degree one in $(K, H, N)$.


## Depends on

- [Rossi-Hansberg–Wright urban growth model](urban-growth-model.md)

## Proof depends on

None beyond the statement prerequisites.

## Sources

- E. Rossi-Hansberg and M. L. J. Wright, "Urban structure and growth", *Review of Economic Studies* 74(2):597–624, 2007, <https://doi.org/10.1111/j.1467-937X.2007.00432.x>: Section 2.6 (efficient allocations: the planner's resource constraint (6)) and Section 3.1 (the resource constraint in industry aggregates, the optimal number of cities (10), total commuting costs (11), the condition $\gamma_j + \epsilon_j < 1/2$, net output (12) with $F_j$, $\hat A_{tj}$, $\hat\alpha_j$, $\hat\beta_j$, $\hat\phi_j$, and Proposition 2). (Read in the published version.)
