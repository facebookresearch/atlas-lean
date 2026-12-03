# With no emission tax the extended exchange economy has exactly three interior equilibria

Consider the source's Example 3, an [emission tax production economy](emission-tax-production-economies-and-emission-tax-equilibrium.md) with no production and commodities $0, 1, 2$, where commodity $0$ is regulated. There are two agents with consumption set $\mathbb{R}^3_{\ge 0}$. Agent 1 has endowment $(0.2, 2, r)$ and agent 2 has $(0.2, r, 2)$, where $r = 2^{8/9} - 2^{1/9}$. The utilities are

$$
U_1 = x_{11} - \tfrac18x_{21}^{-8} - \tfrac1{10}x_{01}^2, \qquad U_2 = x_{22} - \tfrac18x_{12}^{-8} - \tfrac12x_{02}^2,
$$

where $x_{ki}$ is agent $i$'s consumption of commodity $k$. The compliance region is $\mathbb{R}_{\le 0} \times \{0\}^2$. Take the emission tax rate to be $t = 0$, so the price of commodity $0$ is $0$, and write $\rho = p_1/p_2$.

**Theorem.**

1. In every equilibrium both agents consume none of commodity $0$, so the whole endowment $0.4$ of it is emitted.
2. The equilibria with interior consumption of commodities 1 and 2 are exactly those with $\rho \in \{1/2, 1, 2\}$. In them, $x_{21} = \rho^{1/9}$, $x_{12} = \rho^{-1/9}$, $x_{11} = 2 + (r - \rho^{1/9})/\rho$ and $x_{22} = 2 + \rho r - \rho^{8/9}$.

**Proof.** *Part 1.* At price $0$ for commodity $0$, its consumption does not enter the budget, and each utility is strictly decreasing in it. So each agent consumes none, and the net emission $(-0.4, 0, 0)$ lies in the compliance region.

*Part 2.* With interior consumption, agent 1's first-order condition is $x_{21}^{-9} = p_2/p_1$, so $x_{21} = \rho^{1/9}$, and its budget gives $x_{11}$. Likewise agent 2 has $x_{12} = \rho^{-1/9}$, and its budget gives $x_{22} = \rho r + 2 - \rho x_{12}$. By Walras' law, it suffices to clear the market for commodity 2:

$$
f(\rho) = \rho^{1/9} - \rho^{8/9} + r(\rho - 1) = 0.
$$

Substituting $u = \rho^{1/9} > 0$ gives the polynomial $ru^9 - u^8 + u - r$. Its coefficients change sign three times, so by Descartes' rule of signs it has at most three positive roots. One checks $f(1) = 0$, $f(2) = 2^{1/9} - 2^{8/9} + r = 0$, and $f(1/2) = 2^{-1/9} - 2^{-8/9} - r/2 = 0$, the last because $2(2^{-1/9} - 2^{-8/9}) = 2^{8/9} - 2^{1/9}$. At each of these $\rho$ the displayed consumptions are positive: at $\rho = 2$, for instance, $x_{22} = 2 + 2r - 2^{8/9} > 0$. So the three candidates are equilibria.

This is the tax-rate-$0$ row of the source's Table I. Apart from commodity $0$, this is the exchange economy of Mas-Colell, Whinston and Green, Example 15.B.2. The source's equilibrium branches for positive tax rates are computed numerically, from demands derived in its Supplementary Material; they are not reproduced here.

## Depends on

- [Emission tax production economies and emission tax equilibrium](emission-tax-production-economies-and-emission-tax-equilibrium.md)

## Proof depends on

None beyond the page linked under Depends on.

## Sources

- R. M. Anderson and H. Duanmu, "Cap-and-trade and carbon tax meet Arrow–Debreu", *Econometrica* 93(2):357–393, 2025, <https://doi.org/10.3982/ECTA22923>; version of record: Section 5.2, Example 3, Table I (tax rate $0$), printed pp. 377–379.
