# Dixit-Norman gains from trade without lump-sum compensation

Gains from trade can be distributed without lump-sum transfers: commodity and factor taxes that freeze consumer prices at their autarky levels while producers face world prices give a weak Pareto improvement with nonnegative government revenue.

**Setting.** A small open economy has constant-returns technologies as in the [factor-endowment economy](competitive-factor-endowment-economy.md), with GDP function $G(p,v)$. Consumers $h=1,\dots,H$ have continuous, locally nonsatiated preferences over goods consumed $x_h\in\mathbb{R}^n_{+}$ and factor services supplied $v_h\in\mathbb{R}^m_{+}$. In autarky, consumer goods prices $p^a$ and factor prices $w^a$ clear all markets, with consumption $x^a=\sum_hx^a_h$ and factor supplies $v^a=\sum_hv^a_h$; under constant returns there are no profits, so $p^a\cdot x^a_h=w^a\cdot v^a_h$. World prices are $p^w\gg 0$.

**Theorem (Dixit & Norman 1986).** Let the government set consumer prices of goods at $p^a$ and consumer factor prices at $w^a$, through commodity and factor taxes, while producers face goods prices $p^w$ and the factor prices $w^f=\nabla_vG(p^w,v^a)$ (assumed to exist). Then there is an equilibrium in which every consumer chooses the autarky bundle $(x^a_h,v^a_h)$, so no one is worse off than in autarky, and government revenue is

$$
R=p^w\cdot y^f-p^w\cdot x^a=G(p^w,v^a)-p^w\cdot y^a\ge 0,
$$

where $y^f$ maximizes $p^w\cdot y$ on $Y(v^a)$. If $R>0$, it can be returned through a further small change in consumer prices to obtain a strict Pareto improvement under mild regularity.

## Expansion

- Show each consumer faces exactly the autarky budget set, so the autarky choice remains optimal and utility is unchanged.
- Compute revenue as the producer-consumer price wedge times quantities and use zero profits and consumer budget identities to reduce it to G(p^w, v^a) minus the world value of autarky consumption.
- Use that the autarky output is feasible with endowment v^a to conclude G(p^w, v^a) is at least the world value of autarky output, hence revenue is nonnegative.
- For strict improvement, perturb a consumer price of a good with positive net demand to distribute a positive surplus while keeping revenue nonnegative.

## Depends on

- [Samuelson-Kemp gains from trade with lump-sum transfers](samuelson-kemp-gains-from-trade.md)

## Proof depends on

- [Samuelson-Kemp gains from trade with lump-sum transfers](samuelson-kemp-gains-from-trade.md)
- [Competitive constant-returns economy with factor endowments](competitive-factor-endowment-economy.md)

## Sources

- [Dixit & Norman (1986), Gains from trade without lump-sum compensation, Journal of International Economics](https://doi.org/10.1016/0022-1996(86)90008-5)
