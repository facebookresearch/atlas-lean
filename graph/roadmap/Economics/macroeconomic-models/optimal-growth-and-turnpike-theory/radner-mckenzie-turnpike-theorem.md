# Radner–McKenzie Turnpike Theorem

The turnpike theorem says that a long production program designed only to maximize the value of final stocks spends almost all of its time near the path of maximal balanced growth, the von Neumann ray, whatever the initial stocks and the final valuation. Radner (1961) proved the theorem for a general convex technology with a strict von Neumann ray, bounding the number of periods the program spends away from the ray independently of the planning horizon. McKenzie (1963) proved turnpike theorems for generalized Leontief models, in which each process produces a single good and capital goods are used in production.

## Statement

Work in the von Neumann model of [Neoclassical and Stochastic Growth Models](neoclassical-and-stochastic-growth-models.md) with technology $T$ and a strict von Neumann ray $(\bar x, \lambda, \bar p)$. Let the final valuation $u : \mathbb{R}^m_+ \to [0, \infty)$ be continuous and homogeneous of degree one with $u(\bar x) > 0$, and suppose there is $K > 0$ with $u(x) \le K \, \bar p \cdot x$ for every $x \ge 0$. Let the initial stocks $x_0$ be such that some program from $x_0$ reaches a positive multiple of $\bar x$.

Then for every $\varepsilon > 0$ there is an integer $N_\varepsilon$, depending on $\varepsilon$, $T$, $u$ and $x_0$ but not on the horizon, such that for every horizon $N$ and every program $x_0, x_1, \dots, x_N$ that maximizes $u(x_N)$ among programs of length $N$ from $x_0$, the number of dates $t \in \{0, \dots, N\}$ with

$$
x_t = 0 \quad \text{or} \quad d(x_t, \bar x) \ge \varepsilon
$$

is at most $N_\varepsilon$.

McKenzie (1963) replaces strictness by a condition on the von Neumann facet $F = \lbrace (x, y) \in T : \bar p \cdot y = \lambda \, \bar p \cdot x \rbrace$ of a generalized Leontief technology, in which each process produces a single good and several processes may produce each good: if the facet satisfies McKenzie's facet stability condition—every infinite sequence $(x_t)_{t \ge 0}$ with $(x_{t-1}, x_t) \in F$ and $x_t \ne 0$ for all $t$ satisfies $d(x_t, \bar x) \to 0$ as $t \to \infty$ (ruling out cyclic paths inside $F$)—then the conclusion above holds, with $N_\varepsilon$ independent of the horizon.

## Depends on

- [Neoclassical and Stochastic Growth Models](neoclassical-and-stochastic-growth-models.md)

## Proof depends on

- [Neoclassical and Stochastic Growth Models](neoclassical-and-stochastic-growth-models.md)
- [Karush–Kuhn–Tucker Conditions](../../../Analysis/convex-analysis-and-variations/first-order-conditions-for-convexity/karush-kuhn-tucker-mixed.md)

## Expansion

1. **Value lower bound.** Using the program from $x_0$ that reaches a multiple $\gamma \bar x$ in $N_0$ periods and then grows along the ray, show that an optimal program of length $N \ge N_0$ satisfies $u(x_N) \ge c \lambda^N$ for a constant $c > 0$ independent of $N$.
2. **Price-value accounting.** Along any program, $\bar p \cdot x_t \le \lambda \, \bar p \cdot x_{t-1}$. Strictness of the ray and compactness of the set of normalized pairs at angular distance at least $\varepsilon$ from the ray give $\delta < 1$ with $\bar p \cdot x_t \le \delta \lambda \, \bar p \cdot x_{t-1}$ whenever $x_{t-1}$ is at angular distance at least $\varepsilon$ from $\bar x$; this compactness step needs care where $\bar p \cdot x$ can vanish.
3. **Counting.** If a program spends $k$ periods away from the ray, then $u(x_N) \le K \, \bar p \cdot x_N \le K \delta^k \lambda^N \bar p \cdot x_0$. Comparing with step 1 bounds $k$ by a constant independent of $N$.
4. **McKenzie's case.** Without strictness, the uniform factor $\delta < 1$ of step 2 can fail for processes in the facet $F$. McKenzie's argument for generalized Leontief technologies uses facet stability to show that any program remaining near $F$ for sufficiently many periods must approach $\bar x$ in angular distance (ruling out periodic cycles inside $F$), which restores a counting bound of the form in step 3; the expansion needs this argument from his paper.

## Sources

- Roy Radner, "Paths of Economic Growth that are Optimal with Regard only to Final States: A Turnpike Theorem", *The Review of Economic Studies* 28(2):98–104, 1961, [doi:10.2307/2295707](https://doi.org/10.2307/2295707).
- Lionel W. McKenzie, "Turnpike Theorems for a Generalized Leontief Model", *Econometrica* 31(1/2):165–180, 1963, [doi:10.2307/1910955](https://doi.org/10.2307/1910955).
