# Samuelson-Kemp gains from trade with lump-sum transfers

For a small competitive economy, moving from autarky to free trade at any strictly positive world prices, combined with suitable lump-sum transfers, can leave every consumer at least as well off as in autarky.

**Setting.** A small open economy has a closed feasible output set $Y\subseteq\mathbb{R}^n_{+}$ and consumers $h=1,\dots,H$ with continuous, locally nonsatiated utilities $u_h$ on $\mathbb{R}^n_{+}$. Let $(p^a,y^a,(x^a_h)_h)$ be an [autarky equilibrium](autarky-and-free-trade-equilibria.md). World prices $p^w\gg 0$ are given, and $y^f$ maximizes $p^w\cdot y$ on $Y$ (a maximizer is assumed to exist), with national income $I=p^w\cdot y^f$.

**Theorem (Samuelson 1939; Kemp 1962; Grandmont & McFadden 1972).** There are lump-sum incomes $I_h\ge 0$ with $\sum_hI_h=I$ such that, if each consumer chooses a utility-maximizing bundle $x^f_h$ in $\{x\in\mathbb{R}^n_{+}:p^w\cdot x\le I_h\}$, then

$$
u_h(x^f_h)\ge u_h(x^a_h)\quad\text{for every}\ h,
$$

and trade is balanced: $p^w\cdot\big(y^f-\sum_hx^f_h\big)=0$.

**Proof.** Set $I_h=p^w\cdot x^a_h+\frac{1}{H}\big(I-p^w\cdot y^a\big)$. Since $y^a\in Y$, $I\ge p^w\cdot y^a=\sum_hp^w\cdot x^a_h$, so $I_h\ge p^w\cdot x^a_h$ and $\sum_hI_h=I$. Each budget set is compact because $p^w\gg 0$, so a maximizer exists, and $x^a_h$ is affordable, giving $u_h(x^f_h)\ge u_h(x^a_h)$. Local nonsatiation makes every budget bind, so trade is balanced.

**Remark.** Grandmont and McFadden extend the result to economies with variable factor supplies and to a large country whose world prices respond to its trade.

## Depends on

- [Autarky and free-trade competitive equilibria of a trading economy](autarky-and-free-trade-equilibria.md)

## Proof depends on

None.

## Sources

- [Samuelson (1939), The gains from international trade, Canadian Journal of Economics and Political Science](https://doi.org/10.2307/137133)
- [Kemp (1962), The gain from international trade, Economic Journal](https://doi.org/10.2307/2228352)
- [Grandmont & McFadden (1972), A technical note on classical gains from trade, Journal of International Economics](https://doi.org/10.1016/0022-1996(72)90029-3)
