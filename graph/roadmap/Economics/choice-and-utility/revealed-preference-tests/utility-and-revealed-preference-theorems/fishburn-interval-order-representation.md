# Fishburn: interval orders have interval representations

Fishburn proved that on a countable set every interval order arises from assigning each object a real interval, one object beating another exactly when its interval lies entirely to the right.

**Setting.** Let $X$ be a countable nonempty set and $P$ a binary relation on $X$.

**Theorem (Fishburn 1970).** The relation $P$ is an interval order if and only if there are $l, r \colon X \to \mathbb{R}$ with $l(x) \le r(x)$ for every $x$ and

$$
xPy \iff l(x) > r(y) \quad \text{for all } x, y \in X.
$$

**Remarks.** Necessity: $l(x) > r(x)$ is impossible, and if $l(x) > r(y)$, $l(z) > r(w)$ and $l(x) \le r(w)$ then $l(z) > l(x) > r(y)$, which is the Ferrers condition. Sufficiency: by the Ferrers condition the sets $\{z : xPz\}$ are nested, as are the sets $\{z : zPx\}$; these chains induce weak orders on the countable set $X$, which are representable by real functions that can be aligned so that $l \le r$. On uncountable sets an order-separability condition is needed.

## Depends on

- [Interval order](interval-order.md)

## Proof depends on

- [Interval order](interval-order.md)

## Sources

- [Fishburn, P. C. (1970). Intransitive indifference with unequal indifference intervals. Journal of Mathematical Psychology 7, 144-149.](https://doi.org/10.1016/0022-2496(70)90062-3)
