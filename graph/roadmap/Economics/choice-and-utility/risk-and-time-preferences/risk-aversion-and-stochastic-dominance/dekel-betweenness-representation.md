# Dekel implicit expected utility under betweenness

Dekel characterized preferences over lotteries whose indifference sets are convex in both directions: under betweenness, the value of a lottery is the root of an expected local utility depending on that value.

**Setting.** Let $X = [m, M]$ with $m < M$ and let $\Delta$ be the Borel probability measures on $X$ with the weak topology. Let $\succsim$ be a continuous complete preorder on $\Delta$ that is strictly monotone with respect to first-order stochastic dominance (it strictly prefers a dominating distribution unless the two distributions coincide). It satisfies *betweenness* if for all $p,q$ and $\alpha \in (0,1)$, $p \succ q$ implies $p \succ \alpha p + (1-\alpha) q \succ q$, and $p \sim q$ implies $p \sim \alpha p + (1-\alpha) q$.

**Theorem (Dekel 1986).** The relation $\succsim$ satisfies betweenness if and only if there is a continuous $u \colon X \times [0,1] \to \mathbb{R}$, strictly increasing in its first argument, such that for every $p \in \Delta$ the equation

$$
\int_X u(x, v)\,dp(x) = 0
$$

has a unique solution $v = V(p) \in [0,1]$, and $V$ represents $\succsim$.

**Remarks.** Expected utility corresponds to $u(x,v) = \varphi(x) - v$ with $\varphi$ normalized to $[0,1]$, and Chew's weighted utility to $u(x,v) = \omega(x)(\varphi(x) - v)$ with $\omega > 0$. Each indifference set is the intersection of $\Delta$ with a hyperplane of measures, so the preference is both quasiconvex and quasiconcave.

## Depends on

None.

## Proof depends on

None.

## Expansion

- Normalize a continuous utility $V$ with values in $[0,1]$ using sure prizes $m$ and $M$.
- Betweenness and continuity make each indifference set $\{p : V(p) = v\}$ the trace of a closed hyperplane, so there is a continuous $u(\cdot, v)$ with $\int u(x,v)\,dp = 0$ exactly on that set.
- Orient each $u(\cdot, v)$ so that the integral is positive above level $v$ and negative below; monotonicity makes it increasing in $x$ and gives uniqueness of the root.

## Sources

- [Dekel, E. (1986). An axiomatization of preferences under uncertainty: weakening the independence axiom. Journal of Economic Theory 40, 304-318.](https://doi.org/10.1016/0022-0531(86)90076-1)
