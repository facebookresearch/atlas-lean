# Universality of fixation on Erdős–Rényi graphs

This page asks how the fixation probability of a single mutant in the Moran process behaves on large random population structures, namely generalized Erdős–Rényi graphs whose directed edge weights are drawn independently from one fixed distribution, compared with the well-mixed value.

Run the Moran process on a weighted directed graph $G_n = (V_n, W_n)$ with vertex set $V_n$ of $n$ vertices and weight matrix $W_n = [w_{ij}]$: a mutant of fitness $r > 0$ or a resident of fitness $1$ is chosen to reproduce with probability proportional to fitness, and the offspring of the individual at $i$ replaces the individual at $j$ with probability $w_{ij}$. Let $\rho_{G_n}(r)$ be the fixation probability of a single mutant at a uniformly random vertex and $\rho_n(r) = (1 - r^{-1})/(1 - r^{-n})$ the well-mixed value (with $\rho_n(1) = 1/n$).

In the generalized Erdős–Rényi model, for each ordered pair of distinct vertices $i \ne j$ a raw weight $x_{ij} \ge 0$ is drawn for the directed edge from $i$ to $j$. Here $\mu$ is a probability distribution on $[0, \infty)$, $X$ denotes a random variable with law $\mu$, $p = \Pr[X > 0]$ is the probability that an edge of some positive weight is present, and $C_0 > 0$ is a constant. The row-normalized weights are $w_{ij} = x_{ij}/\sum_{k \ne i} x_{ik}$, where the sum runs over the raw weights $x_{ik}$ of all edges leaving $i$. The unnormalized weights are $w_{ij} = x_{ij}$.

**Theorem.** Let the raw directed edge weights $x_{ij}$ ($i \ne j$) be independent draws from a fixed nonnegative distribution $\mu$ independent of $n$ with $\Pr[X > 0] = p > 0$ and stretched-exponential tail $\Pr[X > x] \le C_0 e^{-x^{1/C_0}}$ for all $x > 0$, with row-normalized weights $w_{ij} = x_{ij}/\sum_k x_{ik}$ (and analogously for unnormalized weights). Then there exist constants $C, \xi, \nu > 0$ independent of $n$ such that, with probability greater than $1 - \exp(-\nu(\log n)^{1+\xi})$, $\sup_{r > 0} |\rho_{G_n}(r) - \rho_n(r)| \le C (\log n)^{C + C\xi}/\sqrt{n}$. In words: as random population structures become large, their fixation probabilities converge to the well-mixed value, independently of the microscopic edge distribution.

## Depends on

- [Is Fixation Function](is-fixation-function.md)
- [Fixation probability of the Moran process](../../population-genetics/moran-model/moran-fixation.md)
- [Robust isothermal theorem](robust-isothermal-theorem.md)

## Proof depends on

- [Robust isothermal theorem](robust-isothermal-theorem.md)

## Proof sketch

For random graphs, large-deviation estimates show that every vertex temperature (sum of incoming weights) concentrates near $1$. They also show that the outgoing and ingoing weights of every vertex set $S$ are of the order of $\min(|S|, n - |S|)$ for every $S$ simultaneously, with failure probability $\exp(-\nu(\log n)^{1+\xi})$. Together these verify the robust isothermal theorem's hypothesis with $\varepsilon \to 0$. Simulations of small-world (Watts–Strogatz) and directed preferential-attachment graphs show the same Moran-type behaviour, which the source conjectures to be universal for many random graph models. Degenerate graphs (one-rooted or disconnected) occur with vanishing probability.

## Sources

- B. Adlam, M. A. Nowak, "Universality of fixation probabilities in randomly structured populations", Scientific Reports (2014), <https://doi.org/10.1038/srep06692> (PMC4209402). Main text, Theorem (main result), Eq. (5); SI Definitions 2.4 and 4.1, Theorems 2.1 and 4.2.
