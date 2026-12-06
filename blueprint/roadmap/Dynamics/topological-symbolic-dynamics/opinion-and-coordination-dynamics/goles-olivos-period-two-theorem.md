# Goles–Olivos period-two theorem for synchronous majority dynamics

For synchronous binary threshold majority dynamics on $\{-1, +1\}^n$ with any real symmetric weight matrix $W = W^\top$ and threshold vector $\theta \in \mathbb{R}^n$, every orbit eventually enters either a fixed point or a cycle of period $2$. No cycle of minimal period $3$ or greater can exist.

## Statement

Let $n \ge 1$, let $W = (w_{ij}) \in \mathbb{R}^{n \times n}$ be symmetric ($w_{ij} = w_{ji}$), and let $\theta \in \mathbb{R}^n$. Consider the synchronous update $s_i(t + 1) = \sigma\bigl(\sum_{j=1}^n w_{ij} s_j(t) - \theta_i\bigr)$ on $\{-1, +1\}^n$ (with $\sigma(u) = +1$ for $u \ge 0$ and $-1$ for $u < 0$). Then for every initial configuration $s(0) \in \{-1, +1\}^n$, there exists $T \in \mathbb{Z}_{\ge 0}$ such that

$$
s(t + 2) = s(t) \qquad \text{for all } t \ge T.
$$

Thus every attractor of synchronous symmetric threshold dynamics is either a fixed point ($s(T + 1) = s(T)$) or a two-cycle ($s(T + 1) \ne s(T)$ and $s(T + 2) = s(T)$). Symmetry of $W$ is essential: for a directed $n$-cycle ($w_{i, i-1} = 1$, $\theta = 0$), shifting a single $+1$ around the cycle produces a synchronous orbit of minimal period $n$.

## Proof idea

Because $\{-1, +1\}^n$ is finite, the set of strictly negative local field values $\{h_i(s) : s \in \{-1, +1\}^n,\; h_i(s) < 0\}$ is finite. Choose $\delta > 0$ strictly smaller than $\min\{-h_i(s) : h_i(s) < 0\}$ (or any $\delta > 0$ if none exist), and set $\tilde{\theta}_i = \theta_i - \delta$. Then $\tilde{h}_i(s) = h_i(s) + \delta$ is never zero on $\{-1, +1\}^n$ and satisfies $\sigma(\tilde{h}_i(s)) = \sigma(h_i(s))$ identically, so the dynamics is unchanged. Define the bilinear Lyapunov energy

$$
E(t) = -\sum_{i,j=1}^n w_{ij} s_i(t) s_j(t - 1) + \sum_{i=1}^n \tilde{\theta}_i \bigl(s_i(t) + s_i(t - 1)\bigr) \qquad (t \ge 1).
$$

Using $w_{ij} = w_{ji}$, the one-step difference simplifies to

$$
E(t + 1) - E(t) = -\sum_{i=1}^n \bigl(s_i(t + 1) - s_i(t - 1)\bigr)\, \tilde{h}_i(s(t)).
$$

Whenever $s_i(t + 1) \ne s_i(t - 1)$, $s_i(t + 1) - s_i(t - 1) = 2 s_i(t + 1)$ has the exact same sign as the nonzero quantity $\tilde{h}_i(s(t))$, so every changed coordinate contributes $-2|\tilde{h}_i(s(t))| < 0$. Hence $E(t + 1) < E(t)$ whenever $s(t + 1) \ne s(t - 1)$. Since $E$ takes only finitely many values on $\{-1, +1\}^{2n}$, eventually $s(t + 1) = s(t - 1)$ for all $t \ge T + 1$.

## Depends on

- [Threshold majority dynamics on symmetric weighted graphs](threshold-majority-dynamics-on-weighted-graphs.md)

## Proof depends on

- [Threshold majority dynamics on symmetric weighted graphs](threshold-majority-dynamics-on-weighted-graphs.md)
- [Orbits in a finite set are eventually periodic](../eventually-periodic-sequences/of-finite-orbit.md)

## Sources

- E. Goles and J. Olivos, ["Periodic behaviour of generalized threshold functions"](https://doi.org/10.1016/0012-365X(80)90121-1), *Discrete Mathematics* 30 (1980), no. 2, 187–189, Theorem 1.
- S. Poljak and D. Turzík, ["On an application of convexity to discrete systems"](https://doi.org/10.1016/0166-218X(86)90024-7), *Discrete Applied Mathematics* 13 (1986), no. 1, 27–32.
