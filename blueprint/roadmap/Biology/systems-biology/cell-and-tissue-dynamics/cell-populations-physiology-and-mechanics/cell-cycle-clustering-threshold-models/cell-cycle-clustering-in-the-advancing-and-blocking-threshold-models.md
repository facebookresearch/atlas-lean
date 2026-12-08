# Cell cycle clustering in the advancing and blocking threshold models

**Model.** Each of $N$ cells has a cell-cycle coordinate $x_i \in [0,1)$ (logarithmic volume between birth at $0$ and division at $1$, time normalized so the mean cycle length is $1$); at $x_i = 1$ the cell divides and the coordinate resets to $0$, and coordinates are read on the circle. A signaling region $S \subset [0,1)$ (a portion of S-phase) influences a preceding responsive region $R = [r, s]$ (a portion of G1) through a threshold $\tau$ on the fraction of cells in $S$:

$$
\frac{\mathrm{d}x_i}{\mathrm{d}t} = \begin{cases} 1 & x_i \notin R,\\ 1 + F(\#\{\text{cells in } S\}) & x_i \in R. \end{cases}
$$

- **Advancing model** (positive feedback, $F \to +\infty$ above threshold): whenever the fraction of cells in $S$ exceeds $\tau$, all cells in $R$ jump instantly to the start of $S$.
- **Blocking model** (negative feedback): while the fraction of cells in $S$ is at least $\tau$, cells reaching $s$ wait there; when the fraction drops below $\tau$, all waiting cells enter $S$ together.

Cells merged in either way stay synchronized forever and form a **cluster**; a cluster large enough to exceed $\tau$ by itself is **critical**.

**Theorem (advancing model).** Let $w$ be the initial distribution of cells.

- If $w$ exceeds the threshold on every interval of length $|S|$, except possibly inside $R$, the trajectory converges to a periodic orbit.
- If $w$ is below threshold on every interval of length $|S|$, it is an equilibrium (the profile simply rotates).
- Every other initial condition converges to an equilibrium with finitely many critical clusters separated by voids of length at least $|R| + |S|$.

Consequently at most $\lfloor (|R| + |S|)^{-1}\rfloor$ critical clusters can persist.

**Theorem (blocking model).** At most $\lceil |S|^{-1}\rceil$ critical clusters can persist. If the initial cell density everywhere exceeds twice the threshold, exactly $\lceil |S|^{-1}\rceil$ clusters form and persist.

**Perturbed models (the source's Section 3.1).** Each cell's progression is perturbed independently of the other cells, as in the source's (3.1):

$$
\frac{\mathrm{d}x_i}{\mathrm{d}t} = \begin{cases} 1 + \epsilon\,\xi_i(x_i,t) & x_i \notin R,\\ 1 + F(\#\{\text{cells in } S\}) + \epsilon\,\xi_i(x_i,t) & x_i \in R, \end{cases} \qquad |\xi_i(x_i,t)| \le 1,
$$

and the perturbation is *small* if $\epsilon < \min(|S|, |R|)/6$. Let $\phi(t, w)$ be the distribution of cells at time $t$ starting from $w = \sum_i \delta_{x_i(0)}$, and let $q(t,x) = \int_{[x, x+|S|] \bmod 1} \phi(t, w)(z)\,\mathrm{d}z$ be the local density. The perturbations are *diffusive* if they satisfy the maximum principle, $\max_x q(t_1,x) > \max_x q(t_2,x)$ and $\min_x q(t_1,x) < \min_x q(t_2,x)$ for any $t_1 < t_2$ not separated by an activation or deactivation of blocking or advancing, and synchronized cells immediately de-synchronize. For perturbed models a **cluster** is any group of at least $\tau$ cells that are within $|S|/3$ of each other in the cell cycle, and it is **critical** if it is large enough to exceed the threshold.

**Theorem (robustness).** In the blocking model with small diffusive perturbations such that $\epsilon < |S|/6$, and an initial distribution of cells with $q(0,x) > 2\tau + 2\epsilon$ for all $x$, the system forms $\lfloor |S|^{-1}\rfloor$, $\lceil |S|^{-1}\rceil$ or $\lceil |S|^{-1}\rceil + 1$ critical clusters, in the sense just defined, within one cell-cycle period, and they persist indefinitely.

## Expansion

In the advancing model, a critical cluster entering $S$ sweeps every cell in $R$ into itself, so it absorbs everything within distance $|R|$ behind it; it can coexist with another critical cluster only if the gap between them exceeds $|R| + |S|$, which bounds their number on the unit circle. In the blocking model, a critical cluster occupying $S$ holds back all cells arriving at $s$ for the time it spends in $S$, about $|S|$. Those cells are released together as the next cluster, so the circle is tiled by clusters spaced about $|S|$ apart. With dense initial data every released group is itself critical, giving exactly $\lceil 1/|S|\rceil$ clusters. Small noise blurs each cluster, but blocking resharpens it every cycle, so the cluster count changes by at most one. Clusters passing through S-phase at regular intervals produce oscillations in population oxygen consumption with period close to an integer divisor of the doubling time, as observed in yeast cultures, and smooth Hill-type feedback in simulations behaves like the idealized models.

## Sources

- Erik M. Boczko, Tomas Gedeon, Chris C. Stowers and Todd Young, "ODE, RDE and SDE Models of Cell Cycle Dynamics and Clustering in Yeast", arXiv (2008), Section 2 (general model, advancing and blocking models; Theorem 2.1, Corollary 2.2, Theorems 2.3 and 2.4), Section 3 (Theorem 3.1), <https://doi.org/10.48550/arXiv.0808.0723>.
