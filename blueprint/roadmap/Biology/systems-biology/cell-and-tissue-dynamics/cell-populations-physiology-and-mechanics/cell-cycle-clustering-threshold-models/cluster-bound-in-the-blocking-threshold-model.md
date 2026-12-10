# Cluster bound in the blocking threshold model

This page concerns the blocking threshold model of the cell cycle, in which enough cells in a signaling region hold back the cells waiting to enter it. It answers how many critical clusters of synchronized cells can persist, in terms of the length of the signaling region.

**Model.** Each of $N$ cells has a cell-cycle coordinate $x_i \in [0,1)$ (logarithmic volume between birth at $0$ and division at $1$, time normalized so the mean cycle length is $1$); at $x_i = 1$ the cell divides and the coordinate resets to $0$, and coordinates are read on the circle. A signaling region $S \subset [0,1)$ (a portion of S-phase) influences a preceding responsive region $R = [r, s]$ (a portion of G1) through a threshold $\tau$ on the fraction of cells in $S$:

$$
\frac{\mathrm{d}x_i}{\mathrm{d}t} = \begin{cases} 1 & x_i \notin R,\\ 1 + F(\#\{\text{cells in } S\}) & x_i \in R. \end{cases}
$$

Here $S$ starts at $s$, the end of $R$; $|S|$ is the length of $S$; and $F$ is the feedback that the number $\#\{\text{cells in } S\}$ of cells in $S$ exerts on the cells in $R$.

- **Blocking model** (negative feedback): while the fraction of cells in $S$ is at least $\tau$, cells reaching $s$ wait there; when the fraction drops below $\tau$, all waiting cells enter $S$ together.

Cells merged in this way stay synchronized forever and form a **cluster**; a cluster large enough to exceed $\tau$ by itself is **critical**. For a real number $y$, $\lceil y \rceil$ is the smallest integer at least $y$.

**Theorem.** Consider the blocking model. At most $\lceil |S|^{-1}\rceil$ critical clusters can persist.

## Expansion

In the blocking model, a critical cluster occupying $S$ holds back all cells arriving at $s$ for the time it spends in $S$, about $|S|$. Those cells are released together as the next cluster, so the circle is tiled by clusters spaced about $|S|$ apart.

## Sources

- Erik M. Boczko, Tomas Gedeon, Chris C. Stowers and Todd Young, "ODE, RDE and SDE Models of Cell Cycle Dynamics and Clustering in Yeast", arXiv (2008), Section 2.6, Theorem 2.3, <https://doi.org/10.48550/arXiv.0808.0723>.
