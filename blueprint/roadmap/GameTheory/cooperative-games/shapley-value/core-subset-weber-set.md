# The core is contained in the Weber set

Let $N$ be a finite nonempty set of players and let $v$ be a cooperative game with transferable utility on $N$, so that $v(\emptyset) = 0$; no monotonicity, superadditivity, balancedness or convexity of $v$ is assumed. In particular, the inclusion does not assert that the core is nonempty. Then every core allocation of $v$ lies in the Weber set $W(v)$: if a payoff vector $x \in \mathbb{R}^N$ satisfies $\sum_{i \in N} x_i = v(N)$ and $\sum_{i \in S} x_i \ge v(S)$ for every coalition $S \subseteq N$, then $x \in W(v)$.

## Proof sketch

Write $x(S) = \sum_{i \in S} x_i$ and $y \cdot z = \sum_{i \in N} y_i z_i$. The set $W(v)$ is the convex hull of finitely many points, so it is compact, hence closed, and convex. Suppose that a core allocation $x$ is not in $W(v)$. Strict separation of the point $x$ from $W(v)$ gives $y \in \mathbb{R}^N$ with $y \cdot w > y \cdot x$ for every $w \in W(v)$. Choose an order of arrival $\sigma$ with $y_{\sigma(1)} \ge \dots \ge y_{\sigma(n)}$ and put $S_k = \{\sigma(1), \dots, \sigma(k)\}$. The first $k$ coordinates of $m^\sigma(v)$ in arrival order add up to $v(S_k)$, since $v(\emptyset) = 0$, so summation by parts gives

$$
y \cdot m^\sigma(v) = y_{\sigma(n)}\, v(N) + \sum_{k=1}^{n-1} \bigl(y_{\sigma(k)} - y_{\sigma(k+1)}\bigr)\, v(S_k).
$$

Since $v(N) = x(N)$, $v(S_k) \le x(S_k)$ and every coefficient $y_{\sigma(k)} - y_{\sigma(k+1)}$ is nonnegative, the right side is at most $y_{\sigma(n)}\, x(N) + \sum_{k=1}^{n-1} (y_{\sigma(k)} - y_{\sigma(k+1)})\, x(S_k) = y \cdot x$, which contradicts $y \cdot m^\sigma(v) > y \cdot x$.

## Depends on

- [Weber set](weber-set.md)
- [Core allocation](../bondareva-shapley-theorem/is-core-allocation.md)

## Proof depends on

- [Strict separation of a point from a closed convex set](../../../Analysis/banach-spaces/duality-and-weak-topologies/hahn-banach-theorem/strict-separation-of-a-point-from-a-closed-convex-set.md)

## Sources

- [Hans Peters, *Game Theory: A Multi-Leveled Approach*](https://doi.org/10.1007/978-3-662-46950-7_18), 2nd ed., Springer (2015), chapter 18, §18.1, Theorem 18.3, pp. 327–329.
