# Trichotomy for the advancing threshold model

This page concerns the long-time behavior of the advancing threshold model of the cell cycle, in which enough cells in a signaling region instantly advance all cells in a preceding responsive region. It answers which initial distributions give periodic orbits or equilibria, and what the limiting equilibria look like.

**Model.** Each of $N$ cells has a cell-cycle coordinate $x_i \in [0,1)$ (logarithmic volume between birth at $0$ and division at $1$, time normalized so the mean cycle length is $1$); at $x_i = 1$ the cell divides and the coordinate resets to $0$, and coordinates are read on the circle. A signaling region $S \subset [0,1)$ (a portion of S-phase) influences a preceding responsive region $R = [r, s]$ (a portion of G1) through a threshold $\tau$ on the fraction of cells in $S$:

$$
\frac{\mathrm{d}x_i}{\mathrm{d}t} = \begin{cases} 1 & x_i \notin R,\\ 1 + F(\#\{\text{cells in } S\}) & x_i \in R. \end{cases}
$$

Here $S$ starts at $s$, the end of $R$; $|R|$ and $|S|$ are the lengths of $R$ and $S$; and $F$ is the feedback that the number $\#\{\text{cells in } S\}$ of cells in $S$ exerts on the cells in $R$.

- **Advancing model** (positive feedback, $F \to +\infty$ above threshold): whenever the fraction of cells in $S$ exceeds $\tau$, all cells in $R$ jump instantly to the start of $S$.

Cells merged in this way stay synchronized forever and form a **cluster**; a cluster large enough to exceed $\tau$ by itself is **critical**.

Let $w = \sum_{i=1}^N \delta_{x_i(0)}$ be the initial distribution of cells and $\phi(t,w)$ the distribution of cells at time $t$ (the **trajectory** starting at $w$). A distribution exceeds (is below) the threshold on an interval when the fraction of cells it places in that interval exceeds (is below) $\tau$. A trajectory is an **equilibrium** if it is stationary in the frame moving with speed $1$, that is $\phi(t,w)(x) = w((x-t) \bmod 1)$ for all $t \ge 0$; it is a **periodic orbit** if it is periodic in that moving frame, that is, there is $T > 0$ with $\phi(T+t,w) = \phi(t,w)$ in the moving frame for all $t \ge 0$. A **void** is an interval of the circle that contains no cells.

**Theorem.** Consider the advancing model and let $w$ be the initial distribution of cells. If $w$ exceeds the threshold on every interval of length $|S|$, except possibly inside $R$, the trajectory converges to a periodic orbit. If $w$ is below threshold on every interval of length $|S|$, it is an equilibrium (the profile simply rotates). Every other initial condition converges to an equilibrium with finitely many critical clusters separated by voids of length at least $|R| + |S|$.

## Expansion

In the advancing model, a critical cluster entering $S$ sweeps every cell in $R$ into itself, so it absorbs everything within distance $|R|$ behind it; it can coexist with another critical cluster only if the gap between them exceeds $|R| + |S|$.

## Sources

- Erik M. Boczko, Tomas Gedeon, Chris C. Stowers and Todd Young, "ODE, RDE and SDE Models of Cell Cycle Dynamics and Clustering in Yeast", arXiv (2008), Section 2.5, Theorem 2.1, <https://doi.org/10.48550/arXiv.0808.0723>.
