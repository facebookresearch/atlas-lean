# Benchmark bequest problem and limit wealth

This page describes a single-dynasty bequest problem with a fixed wage and a fixed interest rate, used as a benchmark for long-run wealth, and the condition under which the dynasty's wealth settles, from every starting wealth, at one and the same long-run level.

- **Preferences.** $U$ and $W$ are smooth, increasing and strictly concave functions, and $U'(c) \to \infty$ as $c \to 0$; $\delta \in (0, 1)$ and $\theta \in [0, 1]$. A parent's utility is $U$ of her consumption plus $\delta$ times a weighted sum, with weights $\theta$ and $1 - \theta$, of her child's value and of $W$ of her child's wealth.
- **Parameters.** $w > 0$ is a wage and $r > -1$ is the rate of interest.

**Definition.** For $w > 0$ and $r > -1$, consider a parent with wealth $y$ who chooses $b \in [0, y]$ to maximize $U(y - b) + \delta[\theta V(y') + (1 - \theta) W(y')]$ with $y' = w + (1 + r) b$, where $V$ is the value function of this problem, and let $y' = \varphi(y; w, r)$ be the optimal choice. Condition [UN] requires that, for every $w > 0$ and $r > -1$, the iterates of $\varphi(\cdot; w, r)$ from every $y > 0$ converge in $[w, \infty]$ to one and the same limit, the *limit wealth* $\Omega(w, r)$.

## Depends on

None.

## Proof depends on

None.

## Sources
- D. Mookherjee and D. Ray, "Inequality and markets: some implications of occupational diversity", *American Economic Journal: Microeconomics* 2(4):38–76, 2010, <https://doi.org/10.1257/mic.2.4.38> (version read: the typeset journal article): Section II.A–B (the benchmark exercise (3), long-run wealth and condition [UN]).
