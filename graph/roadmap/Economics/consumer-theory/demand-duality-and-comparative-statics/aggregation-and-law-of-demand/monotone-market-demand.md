# Monotone (law of demand) demand function

A demand function obeys the law of demand when price changes and the induced demand changes point in opposite directions, in the sense of a nonpositive inner product; this monotonicity is the multi-good analogue of a downward-sloping demand curve.

**Setting.** Fix $n\ge1$ goods, a nonempty convex set $U\subseteq\mathbb{R}^n_{++}$ of prices, and a map $F:U\to\mathbb{R}^n$, typically market demand at fixed incomes, $F(p)=\int f(p,m)\,d\mu(m)$ for an income distribution $\mu$ on $(0,\infty)$.

**Definition (monotone demand).** $F$ is *monotone* on $U$ if

$$
(p-q)\cdot\bigl(F(p)-F(q)\bigr)\le0\qquad\text{for all }p,q\in U,
$$

and *strictly monotone* if the inequality is strict for all $p,q\in U$ with $p\ne q$.

If $U$ is open and $F$ is $C^1$, then $F$ is monotone if and only if $v^{\top}DF(p)\,v\le0$ for all $p\in U$ and $v\in\mathbb{R}^n$; if $v^{\top}DF(p)\,v<0$ for all $p$ and all $v\ne0$, then $F$ is strictly monotone. The Jacobian need not be symmetric. Individual demand at fixed income need not be monotone, for instance in the presence of a Giffen good.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Hildenbrand (1983), On the law of demand, Econometrica 51](https://doi.org/10.2307/1912048)
- [Hildenbrand (1994), Market Demand: Theory and Empirical Evidence, Princeton University Press](https://doi.org/10.1515/9781400863716)
