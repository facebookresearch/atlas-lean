# Bridges between columns of a finitely supported variation

For a finitely supported [variation](variations-of-martingale-transport-plans.md) $\tau$ with first- and second-coordinate supports $X(\tau)$ and $Y(\tau)$, write $x \to x'$ if there are $y > y'$ with $\tau(x, y) \ne 0$ and $\tau(x', y') \ne 0$; $x \leftrightarrow x'$ if $x \to x'$ and $x' \to x$; and call $x''$ a *bridge* over $x$ and $x'$ if $x'' \leftrightarrow x$ and $x'' \leftrightarrow x'$. Let $(x, y)$ satisfy $\tau(x, y) > 0$, and let $G$ be the set of $x' \in X(\tau)$ with $\tau(x', y) < 0$ for which there is a bridge over $x$ and $x'$. Then $\tau(x, y) + \sum_{x' \in G} \tau(x', y) \le 0$.

## Depends on

- [Variations of martingale transport plans](variations-of-martingale-transport-plans.md)

## Proof depends on

- [Variations of martingale transport plans](variations-of-martingale-transport-plans.md)

## Proof

For a finitely supported $\tau$, being a variation means: every row sum $\sum_{x} \tau(x, y')$ and every column sum $\sum_{y'} \tau(x', y')$ vanishes, and every column has $\sum_{y'} \tau(x', y')\, y' = 0$. Each column in $X(\tau)$ therefore has nonzero entries at three or more heights, or at two heights with opposite signs and equal masses, which the zero first moment excludes unless the column vanishes; so each $x' \in X(\tau)$ has nonzero entries both above and below some height, and $x' \leftrightarrow x'$.

If every $x'$ with $\tau(x', y) < 0$ lies in $G$, the row sum at height $y$ gives

$$\tau(x, y) + \sum_{x' \in G} \tau(x', y) = -\sum \{\tau(x'', y) : x'' \ne x,\ \tau(x'', y) > 0\} \le 0.$$

 Otherwise some $x'$ with $\tau(x', y) < 0$ has no bridge over $x$ and $x'$. Then every column $x_0 \in X(\tau)$ has its nonzero entries either all at heights $\ge y$ or all at heights $\le y$, since a column with entries strictly above and strictly below $y$ would satisfy $x_0 \leftrightarrow x$ and $x_0 \leftrightarrow x'$ (both $x$ and $x'$ have entries at height $y$) and be a bridge. Split $X(\tau) = X_1 \sqcup X_2$ accordingly, with $x \in X_1$, and let $\tau_i$ be the restriction of $\tau$ to $X_i \times \mathbb R$. Each $\tau_i$ satisfies the column conditions, and its row sums vanish at every height $y' \ne y$ because only one of $X_1, X_2$ contributes there; since $\tau_i$ has total mass $0$, its row sum at $y$ vanishes too. So $\tau_1$ is a variation. In $\tau_1$, any $x_1$ with $\tau(x_1, y) < 0$ has, by the zero column mean and the side of $y$ on which column $x_1$ lies, entries strictly on the same side of $y$ as those of $x$, giving $x \leftrightarrow x_1$; so $x$ itself is a bridge over $x$ and $x_1$, and every negative entry of $\tau_1$ at height $y$ lies in $G$. The first case, applied to $\tau_1$, gives

$$\tau(x, y) + \sum_{x' \in G} \tau(x', y) \le \tau(x, y) + \sum_{x_1 \in X_1, \tau(x_1, y) < 0} \tau(x_1, y) \le 0.$$

## Sources

- M. Beiglböck and N. Juillet, "On a problem of optimal transport under marginal martingale constraints", *The Annals of Probability* 44(1):42–106, 2016, <https://doi.org/10.1214/14-AOP966>: Appendix B.3, the finite form of the conditions for $V$, the relations $\to$ and $\leftrightarrow$, bridges, and Lemma B.8 with its proof.
