# Exact cluster count in the dense blocking model

This page concerns the blocking threshold model of the cell cycle when the cells start densely spread around the cycle.

**Model.** Each of $N$ cells has a cell-cycle coordinate $x_i \in [0,1)$ (logarithmic volume between birth at $0$ and division at $1$, time normalized so the mean cycle length is $1$); at $x_i = 1$ the cell divides and the coordinate resets to $0$, and coordinates are read on the circle. A signaling region $S \subset [0,1)$ (a portion of S-phase) influences a preceding responsive region $R = [r, s]$ (a portion of G1) through a threshold $\tau$ on the fraction of cells in $S$:

$$
\frac{\mathrm{d}x_i}{\mathrm{d}t} = \begin{cases} 1 & x_i \notin R,\\ 1 + F(\#\{\text{cells in } S\}) & x_i \in R. \end{cases}
$$

Here $S$ starts at $s$, the end of $R$; $|S|$ is the length of $S$; and $F$ is the feedback that the number $\#\{\text{cells in } S\}$ of cells in $S$ exerts on the cells in $R$.

- **Blocking model** (negative feedback): while the fraction of cells in $S$ is at least $\tau$, cells reaching $s$ wait there; when the fraction drops below $\tau$, all waiting cells enter $S$ together.

Cells merged in this way stay synchronized forever and form a **cluster**; a cluster large enough to exceed $\tau$ by itself is **critical**. For a real number $y$, $\lceil y \rceil$ is the smallest integer at least $y$.

Let $\phi(t, w)$ be the distribution of cells at time $t$ starting from $w = \sum_i \delta_{x_i(0)}$, and let $q(t,x) = \int_{[x, x+|S|] \bmod 1} \phi(t, w)(z)\,\mathrm{d}z$ be the local density.

## Depends on

None.

## Proof depends on

None.

## Expansion

A source check should state the density hypothesis, with the cell count normalized consistently with the threshold on the fraction of cells, under which the source's exact cluster count holds.

## Sources

- Erik M. Boczko, Tomas Gedeon, Chris C. Stowers and Todd Young, "ODE, RDE and SDE Models of Cell Cycle Dynamics and Clustering in Yeast", *Journal of Biological Dynamics* 4(4) (2010), 328–345, Section 2 (general model, advancing and blocking models), Section 2.6, Theorem 2.4, <https://doi.org/10.1080/17513750903288003>. Preprint version: arXiv:0808.0723 (2008), <https://doi.org/10.48550/arXiv.0808.0723>.
