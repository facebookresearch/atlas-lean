# Constant mobile expenditure in the core–periphery model

In [Krugman's core–periphery model](krugman-core-periphery-model.md), fix $\lambda \in [0, 1]$ and let $(Y_1, Y_2, G_1, G_2, w_1, w_2)$, with $G_j, w_j > 0$, solve the instantaneous equilibrium system.

**Theorem.** The skilled workers' aggregate nominal expenditure is constant:

$$\lambda w_1 + (1 - \lambda)w_2 = 1.$$

**Proof.** Multiply the wage equation of region 1, $w_1^{\sigma} = Y_1G_1^{\sigma-1} + T^{1-\sigma}Y_2G_2^{\sigma-1}$, by $\lambda w_1^{1-\sigma}$, and that of region 2 by $(1 - \lambda)w_2^{1-\sigma}$, and add:

$$\lambda w_1 + (1 - \lambda)w_2 = Y_1G_1^{\sigma-1}\bigl[\lambda w_1^{1-\sigma} + (1 - \lambda)(Tw_2)^{1-\sigma}\bigr] + Y_2G_2^{\sigma-1}\bigl[\lambda(Tw_1)^{1-\sigma} + (1 - \lambda)w_2^{1-\sigma}\bigr].$$

By the price-index equations the brackets equal $G_1^{1-\sigma}$ and $G_2^{1-\sigma}$, so the right side is $Y_1 + Y_2$, and by the income equations $Y_1 + Y_2 = \mu\bigl(\lambda w_1 + (1 - \lambda)w_2\bigr) + 1 - \mu$. Writing $E = \lambda w_1 + (1 - \lambda)w_2$, this says $E = \mu E + 1 - \mu$, that is $(1 - \mu)(E - 1) = 0$, and $\mu < 1$ gives $E = 1$.

## Depends on

- [Krugman's core–periphery model](krugman-core-periphery-model.md)

## Proof depends on

None beyond the statement prerequisites.

## Sources

- F. Robert-Nicoud, "The structure of simple ‘New Economic Geography’ models (or, On identical twins)", *Journal of Economic Geography* 5(2):201–234, 2005, <https://doi.org/10.1093/jnlecg/lbh037>: Section 2.6, Step 1, equation (16) ("multiply both sides of the wage equations in (11) by $w_j^{1-\sigma}$ and the result follows readily by using the income and price index equations"). The page writes the computation out. (Read in the published version.)
