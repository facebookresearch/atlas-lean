# Rank-dependent utility functional

Rank-dependent utility evaluates a lottery by weighting utilities with differences of transformed decumulative probabilities, so the weight of an outcome depends on its rank as well as its probability.

**Setting.** Let $I \subseteq \mathbb{R}$ be an interval, $u \colon I \to \mathbb{R}$ nondecreasing, and $w \colon [0,1] \to [0,1]$ nondecreasing with $w(0) = 0$ and $w(1) = 1$. A simple lottery $p$ has outcomes $x_1 < x_2 < \dots < x_n$ in $I$ with probabilities $p_1, \dots, p_n \ge 0$ summing to $1$.

**Definition (Rank-dependent utility).** Writing $D_i = p_i + p_{i+1} + \dots + p_n$ for $1 \le i \le n$ and $D_{n+1} = 0$, the rank-dependent utility of $p$ is

$$
V(p) = \sum_{i=1}^{n} u(x_i)\,\bigl[w(D_i) - w(D_{i+1})\bigr].
$$

**Remarks.** The decision weights $w(D_i) - w(D_{i+1})$ are nonnegative and telescope to $w(1) - w(0) = 1$. Equivalently $V(p) = u(x_1) + \sum_{i=2}^{n} \bigl(u(x_i) - u(x_{i-1})\bigr)\,w(D_i)$. If tied outcomes are listed separately the value is unchanged, so $V$ is well defined on lotteries. The choice $w(q) = q$ recovers expected utility, and $u(x) = x$ gives Yaari's dual functional.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Quiggin, J. (1982). A theory of anticipated utility. Journal of Economic Behavior and Organization 3, 323-343.](https://doi.org/10.1016/0167-2681(82)90008-7)
