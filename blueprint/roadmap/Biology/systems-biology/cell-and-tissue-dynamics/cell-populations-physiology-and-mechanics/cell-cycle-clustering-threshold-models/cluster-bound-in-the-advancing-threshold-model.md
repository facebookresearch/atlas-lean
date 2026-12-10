# Cluster bound in the advancing threshold model

This page concerns the advancing threshold model of the cell cycle, in which enough cells in a signaling region instantly advance all cells in a preceding responsive region. It answers how many critical clusters of synchronized cells can persist, in terms of the lengths of the two regions.

**Model.** Each of $N$ cells has a cell-cycle coordinate $x_i \in [0,1)$ (logarithmic volume between birth at $0$ and division at $1$, time normalized so the mean cycle length is $1$); at $x_i = 1$ the cell divides and the coordinate resets to $0$, and coordinates are read on the circle. A signaling region $S \subset [0,1)$ (a portion of S-phase) influences a preceding responsive region $R = [r, s]$ (a portion of G1) through a threshold $\tau$ on the fraction of cells in $S$:

$$
\frac{\mathrm{d}x_i}{\mathrm{d}t} = \begin{cases} 1 & x_i \notin R,\\ 1 + F(\#\{\text{cells in } S\}) & x_i \in R. \end{cases}
$$

Here $S$ starts at $s$, the end of $R$; $|R|$ and $|S|$ are the lengths of $R$ and $S$; and $F$ is the feedback that the number $\#\{\text{cells in } S\}$ of cells in $S$ exerts on the cells in $R$.

- **Advancing model** (positive feedback, $F \to +\infty$ above threshold): whenever the fraction of cells in $S$ exceeds $\tau$, all cells in $R$ jump instantly to the start of $S$.

Cells merged in this way stay synchronized forever and form a **cluster**; a cluster large enough to exceed $\tau$ by itself is **critical**. For a real number $y$, $\lfloor y \rfloor$ is the largest integer at most $y$.

**Theorem.** In the advancing model, at most $\lfloor (|R| + |S|)^{-1}\rfloor$ critical clusters can persist.

## Expansion

In the advancing model, a critical cluster entering $S$ sweeps every cell in $R$ into itself, so it absorbs everything within distance $|R|$ behind it; it can coexist with another critical cluster only if the gap between them exceeds $|R| + |S|$, which bounds their number on the unit circle.

## Sources

- Erik M. Boczko, Tomas Gedeon, Chris C. Stowers and Todd Young, "ODE, RDE and SDE Models of Cell Cycle Dynamics and Clustering in Yeast", arXiv (2008), Section 2.5, Corollary 2.2, <https://doi.org/10.48550/arXiv.0808.0723>.
