# Deardorff general law of comparative advantage

With many goods, a country's free-trade net exports evaluated at its own autarky prices have nonpositive value: on average, goods that were cheap before trade are exported and goods that were dear are imported.

**Setting.** Take a single-consumer economy with feasible output set $Y\subseteq\mathbb{R}^n_{+}$ and continuous, locally nonsatiated utility $u$ on $\mathbb{R}^n_{+}$. Let $(p^a,y^a,x^a)$ be an [autarky equilibrium](autarky-and-free-trade-equilibria.md) and let $(y^f,x^f)$ be a free-trade equilibrium at world prices $p^w\neq 0$, with net exports $T=y^f-x^f$ and $p^w\cdot T=0$. Trade is costless.

**Theorem (Deardorff 1980).** The autarky value of net exports is nonpositive:

$$
p^a\cdot T\le 0.
$$

**Proof.** Since $y^a$ maximizes $p^a\cdot y$ on $Y$, $p^a\cdot y^f\le p^a\cdot y^a=p^a\cdot x^a$. Since $y^f$ maximizes $p^w\cdot y$, $p^w\cdot x^a=p^w\cdot y^a\le p^w\cdot y^f=p^w\cdot x^f$, so $x^a$ is affordable under free trade and $u(x^f)\ge u(x^a)$. If $p^a\cdot x^f<p^a\cdot x^a$, local nonsatiation gives $x'$ with $u(x')>u(x^f)\ge u(x^a)$ and $p^a\cdot x'<p^a\cdot x^a$, contradicting the optimality of $x^a$ at $p^a$. Hence $p^a\cdot x^f\ge p^a\cdot x^a\ge p^a\cdot y^f$.

**Remark.** Deardorff also obtains the inequality with many consumers under suitable compensation, and with a trade surplus or deficit after correcting $T$ for the imbalance.

## Depends on

- [Autarky and free-trade competitive equilibria of a trading economy](autarky-and-free-trade-equilibria.md)

## Proof depends on

None.

## Sources

- [Deardorff (1980), The general validity of the law of comparative advantage, Journal of Political Economy](https://doi.org/10.1086/260915)
