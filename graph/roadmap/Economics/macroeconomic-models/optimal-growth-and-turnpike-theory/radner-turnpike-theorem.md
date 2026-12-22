# Radner's turnpike theorem

Work in the [von Neumann multisector growth model](von-neumann-multisector-growth-model.md) with technology $T$ and a strict von Neumann ray $(\bar x, \lambda, \bar p)$. Let the final valuation $u : \mathbb{R}^m_+ \to [0, \infty)$ be continuous and homogeneous of degree one with $u(\bar x) > 0$, and suppose there is $K > 0$ with $u(x) \le K \, \bar p \cdot x$ for every $x \ge 0$. Let the initial stocks $x_0$ be such that some program from $x_0$ reaches a positive multiple of $\bar x$.

Then for every $\varepsilon > 0$ there is an integer $N_\varepsilon$, depending on $\varepsilon$, $T$, $u$ and $x_0$ but not on the horizon, such that for every horizon $N$ and every program $x_0, x_1, \dots, x_N$ that maximizes $u(x_N)$ among programs of length $N$ from $x_0$, the number of dates $t \in \lbrace 0, \dots, N \rbrace$ with

$$
x_t = 0 \quad \text{or} \quad d(x_t, \bar x) \ge \varepsilon
$$

is at most $N_\varepsilon$. A long program designed only to maximize the value of final stocks thus spends all but a bounded number of periods near the path of maximal balanced growth, whatever the horizon, as Radner (1961) proved.

## Depends on

- [Von Neumann multisector growth model](von-neumann-multisector-growth-model.md)

## Expansion

1. **Value lower bound.** Using the program from $x_0$ that reaches a multiple $\gamma \bar x$ in $N_0$ periods and then grows along the ray, show that an optimal program of length $N \ge N_0$ satisfies $u(x_N) \ge c \lambda^N$ for a constant $c > 0$ independent of $N$.
2. **Price-value accounting.** Along any program, $\bar p \cdot x_t \le \lambda \, \bar p \cdot x_{t-1}$. Strictness of the ray and compactness of the set of normalized pairs at angular distance at least $\varepsilon$ from the ray give $\delta < 1$ with $\bar p \cdot x_t \le \delta \lambda \, \bar p \cdot x_{t-1}$ whenever $x_{t-1}$ is at angular distance at least $\varepsilon$ from $\bar x$; this compactness step needs care where $\bar p \cdot x$ can vanish.
3. **Counting.** If a program spends $k$ periods away from the ray, then $u(x_N) \le K \, \bar p \cdot x_N \le K \delta^k \lambda^N \bar p \cdot x_0$. Comparing with step 1 bounds $k$ by a constant independent of $N$.

## Sources

- Roy Radner, "Paths of Economic Growth that are Optimal with Regard only to Final States: A Turnpike Theorem", *The Review of Economic Studies* 28(2):98–104, 1961, [doi:10.2307/2295707](https://doi.org/10.2307/2295707).
