# Generative miscalibration with adaptive bins

Let $Y$ be a nonempty finite set, let $p$ and $g$ be probability mass functions on $Y$, and let $b\ge 1$ be an integer. For $1\le i\le b$, put

$$
t_i=\sup\left\{z\in[0,1]:\sum_{y\in Y:\,g(y)\le z}g(y)\le i/b\right\}.
$$

The partition $V_b(g)$ consists of the nonempty inverse images under $g$ of $[0,t_1]$ and $(t_{i-1},t_i]$ for $2\le i\le b$. In particular, $t_b=1$, and empty bins contribute no blocks. The miscalibration of $g$ relative to $p$ is the total variation distance from $g$ to the coarsening of $p$ on this partition:

$$
\mathrm{Mis}_b(g,p)=\frac12\sum_{y\in Y}\left|p^{V_b(g)}(y)-g(y)\right|.
$$

## Depends on

- [Coarsening a distribution by a partition](factoid-partition-coarsening.md)

## Proof depends on

None.

## Sources

- A. T. Kalai and S. S. Vempala, *Calibrated Language Models Must Hallucinate*, STOC 2024, arXiv:2311.14648v3, §3.1, Eq. (1), and §3.2, Definition 2, pp. 8–9.
