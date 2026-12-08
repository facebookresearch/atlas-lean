# Robust isothermal theorem

This page asks how far the fixation probability of a single mutant in the Moran process on a weighted directed graph can be from its well-mixed value when the graph is only approximately isothermal, that is, when the outgoing and ingoing edge weights of every vertex set nearly balance.

Run the Moran process on a weighted directed graph $G_n = (V_n, W_n)$ with vertex set $V_n$ of $n$ vertices and weight matrix $W_n = [w_{ij}]$: a mutant of fitness $r > 0$ or a resident of fitness $1$ is chosen to reproduce with probability proportional to fitness, and the offspring of the individual at $i$ replaces the individual at $j$ with probability $w_{ij}$ (rows of $W_n$ normalized to sum to $1$). Let $\rho_{G_n}(r)$ be the fixation probability of a single mutant at a uniformly random vertex and $\rho_n(r) = (1 - r^{-1})/(1 - r^{-n})$ the well-mixed value (with $\rho_n(1) = 1/n$). For a vertex set $S$, let $w_O(S) = \sum_{i \in S,\, j \notin S} w_{ij}$ and $w_I(S) = \sum_{i \notin S,\, j \in S} w_{ij}$ be the total weight of edges leaving and entering $S$. $W_n$ is irreducible when $G_n$ is strongly connected, that is, when every vertex can be reached from every other vertex along edges of positive weight. $W_n$ is doubly stochastic when its columns, as well as its rows, sum to $1$.

**Theorem.** Assume $G_n$ is strongly connected ($W_n$ is irreducible). If, for some $0 \le \varepsilon < 1$, every nonempty proper subset $S \subsetneq V_n$ satisfies $|w_O(S)/w_I(S) - 1| \le \varepsilon$, then $\sup_{r > 0} |\rho_{G_n}(r) - \rho_n(r)| \le \varepsilon$. In particular, at $\varepsilon = 0$ an irreducible doubly stochastic $W_n$ gives $\rho_{G_n}(r) = \rho_n(r)$ (the isothermal theorem).

## Depends on

- [Is Fixation Function](is-fixation-function.md)
- [Isothermal theorem, "if" direction](average-fixation-eq-moran-fixation.md)
- [Fixation probability of the Moran process](../../population-genetics/moran-model/moran-fixation.md)

## Proof depends on

- [Fixation probability of the Moran process](../../population-genetics/moran-model/moran-fixation.md)

## Proof sketch

The fixation probability depends only on the ratios, over subsets $S$ of mutant positions, of the probability of gaining a mutant to that of losing one. These ratios equal $r\,w_O(S)/w_I(S)$. When every ratio $w_O(S)/w_I(S)$ is within $\varepsilon$ of $1$, a coupling with the well-mixed birth–death chain on the mutant count sandwiches $\rho_{G_n}(r)$ between the well-mixed fixation probabilities at fitness $r(1\pm\varepsilon)$. The smoothness of $\rho_n$ in $r$ turns this into a bound continuous in $\varepsilon$.

## Sources

- B. Adlam, M. A. Nowak, "Universality of fixation probabilities in randomly structured populations", Scientific Reports (2014), <https://doi.org/10.1038/srep06692> (PMC4209402). Main text, Theorem (Robust isothermal theorem), assumption (2); SI Section 1.
- E. Lieberman, C. Hauert, M. A. Nowak, "Evolutionary dynamics on graphs", Nature 433 (2005) 312–316, <https://doi.org/10.1038/nature03204>. Main text, the isothermal theorem.
