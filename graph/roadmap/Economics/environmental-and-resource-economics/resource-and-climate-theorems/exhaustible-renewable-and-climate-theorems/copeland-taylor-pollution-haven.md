# Copeland-Taylor North-South trade and pollution

When pollution taxes rise with income, free trade between a rich North and a poor South moves dirty production to the South. In the Copeland–Taylor model it also raises world pollution, which the ranking of the taxes alone does not imply. Between countries with the same ratio of pollution tax to wage, before and after, relative prices do not change, and trade leaves world pollution unchanged if these prices also fix the proportions in which goods are consumed.

**Setting.** Two countries, North and South, produce a continuum of goods $i\in[0,1]$ with pollution intensity strictly increasing in $i$, using effective labor and emissions under constant returns. North's effective labor endowment exceeds South's, preferences are identical and homothetic, pollution is local, and each government sets a pollution tax equal to its residents' marginal damage, which rises with real income. Equilibria are compared in autarky and free trade.

**Theorem (Copeland and Taylor 1994).** Suppose common sector technologies give unit costs $c_i(w,\tau)=\kappa(i)w^{1-\alpha(i)}\tau^{\alpha(i)}$, where $\kappa(i)>0$ and the emissions cost share $\alpha(i)$ is continuous and strictly increasing. If both countries produce sets of positive measure, each good has positive demand, and $\tau_N/w_N>\tau_S/w_S$, then North produces goods below an interior cutoff and South those above it, up to the cutoff good. The world-emissions comparison requires the additional structure of the Copeland–Taylor model; it does not follow from the tax ranking alone.

**World pollution.** Let each resident have the utility $\int_0^1b(i)\log x(i)\,di-\beta E^{\gamma}/\gamma$ with $b>0$, $\int_0^1b(i)\,di=1$, $\beta>0$ and $\gamma\ge1$, where $E$ is the pollution of the resident's own country. The residents' marginal damage, and so the tax, is then $\tau=\beta E^{\gamma-1}Y$ with $Y$ the national income. Both countries have the same pollution $E_A$ in autarky, and in the free-trade equilibrium above $E_N<E_A<E_S$ and $E_N+E_S>2E_A$: free trade raises world pollution.

## Expansion

- Derive each country's optimal pollution tax as an increasing function of real income.
- Show the North-South tax gap gives the South comparative advantage in dirty goods and characterize the threshold good.
- Decompose the change in world pollution into scale, composition and technique effects. The tax gap alone does not sign their sum.
- For the sign under the utility above, let $\theta_j$ be the average of $\alpha$ over the goods that country $j$ produces, weighted by expenditure. Payments for emissions are $\tau_jE_j=\theta_jY_j$, so $\beta E_j^{\gamma}=\theta_j$. In autarky $\theta_j=\bar\theta=\int_0^1\alpha(i)b(i)\,di$ in both countries. With trade $\theta_N<\theta_S$ and $\bar\theta=(Y_N\theta_N+Y_S\theta_S)/(Y_N+Y_S)$. The cutoff good costs the same in both countries, so $\tau_N>\tau_S$, that is $Y_N/Y_S>(E_S/E_N)^{\gamma-1}$. Hence $E_A^{\gamma}<\frac{E_N+E_S}{E_N^{1-\gamma}+E_S^{1-\gamma}}\le\big(\frac{E_N+E_S}{2}\big)^{\gamma}$, where the last step is the convexity of $x^{1-\gamma}$.
- With the same ratio of tax to wage in both countries, before and after, trade only reallocates production: relative prices and the emissions per unit stay the same. If these prices fix the proportions in which all residents consume the goods, as with the utility above, the fixed total labor gives the same world output of each good.

## Depends on

- [Economy of polluting firms with abatement costs](emission-abatement-cost-economy.md)
- [Autarky and free trade equilibria](../../../international-economics/trade-theory-and-policy-theorems/comparative-advantage-and-factor-trade/autarky-and-free-trade-equilibria.md)

## Proof depends on

None.

## Sources

- [Copeland and Taylor (1994), North-South Trade and the Environment, Quarterly Journal of Economics 109, 755-787](https://doi.org/10.2307/2118421)
