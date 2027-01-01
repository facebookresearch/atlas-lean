# Arrow–Debreu exchange market and competitive equilibrium

An [*exchange market*](../../../Economics/general-equilibrium/first-welfare-theorem/exchange-economy.md)
has a finite set $I$ of traders and a finite set $G$ of divisible goods. Neither set is required
to be nonempty. Each trader $i \in I$ has an endowment $e_i \in \mathbb{R}^G_{\ge 0}$ and a
real-valued utility function $u_i$ evaluated on nonnegative bundles.

At prices $p \in \mathbb{R}^G_{\ge 0}$, trader $i$'s
[*demand set*](../../../Economics/not-yet-classified/competitive-equilibrium/demand-set.md)
consists of all bundles $y \ge 0$ that maximize $u_i(y)$ subject to $p \cdot y \le p \cdot e_i$.

An allocation $x = (x_i)_{i \in I}$ and prices $p \ge 0$ form a *competitive equilibrium* exactly when
each $x_i$ belongs to trader $i$'s demand set and markets clear with free disposal: the
[excess demand](../../../Economics/not-yet-classified/competitive-equilibrium/allocation-excess-apply.md)
$z = \sum_i (x_i - e_i)$ satisfies $z_g \le 0$ and $p_g z_g = 0$ for every good $g \in G$.
This definition does not require prices to be normalized or the price vector to be nonzero.

[Local nonsatiation](../../../Economics/general-equilibrium/second-welfare-theorem/locally-nonsatiated.md)
is a separate condition on $u_i$: every nonnegative bundle has arbitrarily close nonnegative
bundles with strictly higher utility.

## Sources

- Kenneth J. Arrow and Gerard Debreu, "Existence of an Equilibrium for a Competitive Economy", Econometrica, 1954.
- Bruno Codenotti and Kasturi Varadarajan, "Computation of Market Equilibria by Convex Programming", Algorithmic Game Theory, Cambridge University Press, 2007.
