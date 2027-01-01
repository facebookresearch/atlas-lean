# Heckscher-Ohlin-Vanek factor-content theorem

Under common technologies, factor price equalization and identical homothetic preferences, the factor services embodied in a country's net exports equal its endowment minus its spending share times the world endowment.

**Setting.** Countries $c=1,\dots,C$ are [factor-endowment economies](competitive-factor-endowment-economy.md) with endowments $V_c\in\mathbb{R}^m_{+}$ and world endowment $V_w=\sum_c V_c$. Assume:

- free trade at common goods prices $p\gg 0$ with factor price equalization, and the same $m\times n$ matrix $A=(a_{ij})$ of factor inputs per unit of final output in all countries, which equal prices alone do not give when techniques tie;
- full employment in every country: $AY_c=V_c$, where $Y_c$ is the output vector;
- identical homothetic preferences, and consumption $C_c=s_cC_w$ with $C_w=\sum_c C_c$ and $s_c=p\cdot C_c/p\cdot C_w\in(0,1)$, which follows when demand at given prices and income is unique;
- world market clearing $C_w=Y_w:=\sum_c Y_c$, in the sense of [free-trade equilibrium](autarky-and-free-trade-equilibria.md).

Net exports are $T_c=Y_c-C_c$ and the factor content of net exports is $F_c=AT_c$.

**Theorem (Vanek 1968).** For every country $c$,

$$
F_c=V_c-s_c\,V_w.
$$

If trade is balanced, $p\cdot T_c=0$, then $s_c=p\cdot Y_c/p\cdot Y_w$ is the country's share of world GDP.

**Proof.** $AT_c=AY_c-s_cAC_w=V_c-s_cAY_w=V_c-s_cV_w$.

## Depends on

- [Competitive constant-returns economy with factor endowments](competitive-factor-endowment-economy.md)
- [Autarky and free-trade competitive equilibria of a trading economy](autarky-and-free-trade-equilibria.md)

## Proof depends on

None.

## Sources

- [Vanek (1968), The factor proportions theory: the n-factor case, Kyklos](https://doi.org/10.1111/j.1467-6435.1968.tb00141.x)
