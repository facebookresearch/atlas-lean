# Cluster count in the perturbed blocking model

This page concerns the blocking threshold model of the cell cycle when each cell's progression is perturbed by small independent noise. It asks how many critical clusters form from dense initial data and whether they persist, so it tests whether clustering is robust.

**Model.** Each of $N$ cells has a cell-cycle coordinate $x_i \in [0,1)$ (logarithmic volume between birth at $0$ and division at $1$, time normalized so the mean cycle length is $1$); at $x_i = 1$ the cell divides and the coordinate resets to $0$, and coordinates are read on the circle. A signaling region $S \subset [0,1)$ (a portion of S-phase) influences a preceding responsive region $R = [r, s]$ (a portion of G1) through a threshold $\tau$ on the fraction of cells in $S$. Here $S$ starts at $s$, the end of $R$; $|R|$ and $|S|$ are the lengths of $R$ and $S$; and $F$ is the feedback that the number $\#\{\text{cells in } S\}$ of cells in $S$ exerts on the cells in $R$.

- **Blocking model** (negative feedback): while the fraction of cells in $S$ is at least $\tau$, cells reaching $s$ wait there; when the fraction drops below $\tau$, all waiting cells enter $S$ together.

**Perturbed model.** Each cell's progression is perturbed independently of the other cells:

$$
\frac{\mathrm{d}x_i}{\mathrm{d}t} = \begin{cases} 1 + \epsilon\,\xi_i(x_i,t) & x_i \notin R,\\ 1 + F(\#\{\text{cells in } S\}) + \epsilon\,\xi_i(x_i,t) & x_i \in R, \end{cases} \qquad |\xi_i(x_i,t)| \le 1,
$$

where $\xi_i$ is the perturbation of cell $i$ and $\epsilon \ge 0$ its size. The perturbation is *small* if $\epsilon < \min(|S|, |R|)/6$. Let $\phi(t, w)$ be the distribution of cells at time $t$ starting from $w = \sum_i \delta_{x_i(0)}$, and let $q(t,x) = \int_{[x, x+|S|] \bmod 1} \phi(t, w)(z)\,\mathrm{d}z$ be the local density. The perturbations are *diffusive* if they satisfy the maximum principle, $\max_x q(t_1,x) > \max_x q(t_2,x)$ and $\min_x q(t_1,x) < \min_x q(t_2,x)$ for any $t_1 < t_2$ not separated by an activation or deactivation of blocking or advancing, and synchronized cells immediately de-synchronize. For perturbed models a **cluster** is any group of at least $\tau$ cells that are within $|S|/3$ of each other in the cell cycle, and it is **critical** if it is large enough to exceed the threshold. For a real number $y$, $\lfloor y \rfloor$ is the largest integer at most $y$ and $\lceil y \rceil$ the smallest integer at least $y$.

**Theorem.** In the blocking model with small diffusive perturbations such that $\epsilon < |S|/6$, and an initial distribution of cells with $q(0,x) > 2\tau + 2\epsilon$ for all $x$, the system forms $\lfloor |S|^{-1}\rfloor$, $\lceil |S|^{-1}\rceil$ or $\lceil |S|^{-1}\rceil + 1$ critical clusters, in the sense just defined, within one cell-cycle period, and they persist indefinitely.

## Expansion

Small noise blurs each cluster, but blocking resharpens it every cycle, so the cluster count changes by at most one.

## Sources

- Erik M. Boczko, Tomas Gedeon, Chris C. Stowers and Todd Young, "ODE, RDE and SDE Models of Cell Cycle Dynamics and Clustering in Yeast", arXiv (2008), Section 3.2, Theorem 3.1, <https://doi.org/10.48550/arXiv.0808.0723>.
