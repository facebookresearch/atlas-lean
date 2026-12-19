# Dornbusch-Fischer-Samuelson continuum Ricardian equilibrium

In a two-country Ricardian model with a continuum of goods ranked by comparative advantage and Cobb-Douglas demand, the relative wage and the dividing good are unique, and a larger relative home labor force lowers the home relative wage.

**Setting.** Home and Foreign have labor forces $L,L^*>0$. Goods are indexed by $z\in[0,1]$ with unit labor requirements $a(z),a^*(z)\in(0,\infty)$, continuous in $z$, and the relative productivity

$$
A(z)=\frac{a^*(z)}{a(z)}
$$

is strictly decreasing. Both countries spend the share $b(z)\,dz$ of income on good $z$, with $b$ continuous, $b>0$ and $\int_0^1b(z)\,dz=1$; write $\theta(z)=\int_0^zb(s)\,ds$. With relative wage $\omega=w/w^*$, good $z$ is produced at Home if $a(z)w\le a^*(z)w^*$, that is if $A(z)\ge\omega$. Trade is free and costless and trade is balanced, as in [free-trade equilibrium](autarky-and-free-trade-equilibria.md).

**Theorem (Dornbusch, Fischer & Samuelson 1977).** There is a unique free-trade equilibrium $(\omega,\tilde z)\in(0,\infty)\times(0,1)$, characterized by

$$
\omega=A(\tilde z),\qquad \omega=\frac{\theta(\tilde z)}{1-\theta(\tilde z)}\cdot\frac{L^*}{L}.
$$

Home produces the goods in $[0,\tilde z]$ and Foreign those in $[\tilde z,1]$. An increase in $L/L^*$ strictly lowers $\omega$ and strictly raises $\tilde z$.

**Proof idea.** The second equation is balanced trade: Home labor income equals world spending on Home goods, $wL=\theta(\tilde z)(wL+w^*L^*)$. The function $B(z)=\frac{\theta(z)}{1-\theta(z)}\frac{L^*}{L}$ increases continuously from $0$ at $z=0$ to $+\infty$ as $z\to 1$, while $A$ is positive, finite and strictly decreasing, so the curves cross exactly once in $(0,1)$. Raising $L/L^*$ shifts $B$ down and moves the crossing down along $A$.

## Depends on

- [Autarky and free-trade competitive equilibria of a trading economy](autarky-and-free-trade-equilibria.md)

## Proof depends on

None.

## Sources

- [Dornbusch, Fischer & Samuelson (1980), Heckscher-Ohlin trade theory with a continuum of goods, Quarterly Journal of Economics (companion paper restating the Ricardian continuum framework)](https://doi.org/10.2307/1885496)
- Dornbusch, R., Fischer, S. & Samuelson, P. A. (1977), Comparative advantage, trade, and payments in a Ricardian model with a continuum of goods, American Economic Review 67.
