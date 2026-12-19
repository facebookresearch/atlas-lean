# Autarky and free-trade competitive equilibria of a trading economy

The two benchmark equilibria of trade theory: autarky, in which domestic production must equal domestic consumption at market-clearing prices, and free trade, in which the economy produces and consumes at given world prices subject to balanced trade.

**Setting.** Take a competitive economy with feasible output set $Y\subseteq\mathbb{R}^n_{+}$, for example $Y=Y(v)$ from the [factor-endowment economy](competitive-factor-endowment-economy.md). There are consumers $h=1,\dots,H$ with continuous, locally nonsatiated preferences on $\mathbb{R}^n_{+}$; national income (the value of production) is divided among them by fixed ownership shares or by stated lump-sum transfers. When $H=1$ preferences are represented by a utility function $u$.

**Definition (Autarky equilibrium).** An autarky equilibrium is a price vector $p^a\in\mathbb{R}^n_{+}\setminus\{0\}$, a production plan $y^a\in Y$ and consumption bundles $x^a_h\in\mathbb{R}^n_{+}$ such that $y^a$ maximizes $p^a\cdot y$ over $Y$, each $x^a_h$ is preference-maximal in consumer $h$'s budget set at $p^a$, and markets clear:

$$
x^a:=\sum_{h=1}^H x^a_h=y^a.
$$

**Definition (Free-trade equilibrium).** Given world prices $p^w\in\mathbb{R}^n_{+}\setminus\{0\}$, a free-trade equilibrium is a production plan $y^f$ maximizing $p^w\cdot y$ over $Y$ and consumption bundles $x^f_h$, each preference-maximal at prices $p^w$, such that the net export vector $T=y^f-x^f$, with $x^f=\sum_h x^f_h$, satisfies balanced trade:

$$
p^w\cdot T=0.
$$

**Conventions.** Trade is costless and there are no taxes unless stated. A positive component $T_j>0$ means good $j$ is exported. For a small open economy $p^w$ is exogenous; in a world equilibrium of countries $c=1,\dots,C$ with common prices $p^w$, world markets clear: $\sum_{c=1}^C T_c=0$.

## Depends on

- [Competitive constant-returns economy with factor endowments](competitive-factor-endowment-economy.md)

## Proof depends on

None.

## Sources

- [Dixit & Norman (1980), Theory of International Trade, Cambridge University Press](https://doi.org/10.1017/cbo9780511628627)
