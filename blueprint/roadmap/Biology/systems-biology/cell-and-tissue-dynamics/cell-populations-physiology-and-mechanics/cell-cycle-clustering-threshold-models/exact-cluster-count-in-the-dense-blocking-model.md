# Exact cluster count in the dense blocking model

This page concerns the blocking threshold model of the cell cycle when the cells start densely spread around the cycle. It answers how many clusters of synchronized cells form and persist from such initial data.

**Model.** Each of $N$ cells has a cell-cycle coordinate $x_i \in [0,1)$ (logarithmic volume between birth at $0$ and division at $1$, time normalized so the mean cycle length is $1$); at $x_i = 1$ the cell divides and the coordinate resets to $0$, and coordinates are read on the circle. A signaling region $S \subset [0,1)$ (a portion of S-phase) influences a preceding responsive region $R = [r, s]$ (a portion of G1) through a threshold $\tau$ on the fraction of cells in $S$:

$$
\frac{\mathrm{d}x_i}{\mathrm{d}t} = \begin{cases} 1 & x_i \notin R,\\ 1 + F(\#\{\text{cells in } S\}) & x_i \in R. \end{cases}
$$

Here $S$ starts at $s$, the end of $R$; $|S|$ is the length of $S$; and $F$ is the feedback that the number $\#\{\text{cells in } S\}$ of cells in $S$ exerts on the cells in $R$.

- **Blocking model** (negative feedback): while the fraction of cells in $S$ is at least $\tau$, cells reaching $s$ wait there; when the fraction drops below $\tau$, all waiting cells enter $S$ together.

Cells merged in this way stay synchronized forever and form a **cluster**; a cluster large enough to exceed $\tau$ by itself is **critical**. For a real number $y$, $\lceil y \rceil$ is the smallest integer at least $y$.

Let $\phi(t, w)$ be the distribution of cells at time $t$ starting from $w = \sum_i \delta_{x_i(0)}$, and let $q(t,x) = \int_{[x, x+|S|] \bmod 1} \phi(t, w)(z)\,\mathrm{d}z$ be the local density, the fraction of cells in the window of length $|S|$ that starts at $x$. The initial cell density everywhere exceeds twice the threshold when $q(0,x) > 2\tau$ for all $x$.

**Theorem.** Consider the blocking model. If the initial cell density everywhere exceeds twice the threshold, exactly $\lceil |S|^{-1}\rceil$ clusters form and persist.

## Expansion

In the blocking model, a critical cluster occupying $S$ holds back all cells arriving at $s$ for the time it spends in $S$, about $|S|$. Those cells are released together as the next cluster, so the circle is tiled by clusters spaced about $|S|$ apart. With dense initial data every released group is itself critical, giving exactly $\lceil 1/|S|\rceil$ clusters.

## Sources

- Erik M. Boczko, Tomas Gedeon, Chris C. Stowers and Todd Young, "ODE, RDE and SDE Models of Cell Cycle Dynamics and Clustering in Yeast", arXiv (2008), Section 2.6, Theorem 2.4, <https://doi.org/10.48550/arXiv.0808.0723>.
