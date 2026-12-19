# Varian weak axiom of profit maximization

Finite price and netput data are consistent with profit maximization exactly when each observed choice earns at least as much as every other observed choice at its own prices, and then a closed convex freely disposable technology rationalizes them. The cost analogue uses WACM.

**Setting.** Observations $(p^t,y^t)$, $t=1,\dots,T$, with $p^t\in\mathbb{R}^n_{++}$ and netputs $y^t\in\mathbb{R}^n$. A set $Y$ rationalizes the data if $y^t\in Y$ and $p^t\cdot y^t\ge p^t\cdot y$ for all $y\in Y$ and all $t$. WAPM is

$$
p^t\cdot y^t\ge p^t\cdot y^s\quad\text{for all }s,t.
$$

**Theorem (Varian 1984).**

1. The following are equivalent: (a) some $Y$ rationalizes the data; (b) WAPM holds; (c) the closed convex free-disposal set $Y_O=\{y:p^t\cdot y\le p^t\cdot y^t\ \forall t\}$ rationalizes the data.
2. Under WAPM, $Y_I=\operatorname{conv}\{y^1,\dots,y^T\}-\mathbb{R}^n_+$ also rationalizes the data, and every closed convex free-disposal rationalizing set $Y$ satisfies $Y_I\subseteq Y\subseteq Y_O$.
3. For single-output data $(w^t,x^t,y^t)$ with $w^t\in\mathbb{R}^n_{++}$, there is an input- and output-disposable technology, not assumed convex, for which each $x^t$ minimizes the cost of producing $y^t$ iff WACM holds: $w^t\cdot x^t\le w^t\cdot x^s$ whenever $y^s\ge y^t$.

## Depends on

- [Linear activity analysis and DEA technology](activity-analysis-dea-technology.md)

## Proof depends on

None.

## Sources

- Varian (1984), The nonparametric approach to production analysis, Econometrica 52(3), 579-597: [doi:10.2307/1913466](https://doi.org/10.2307/1913466)
