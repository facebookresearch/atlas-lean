# Red path and cluster lower bounds on GW trees

This page concerns first passage percolation with recovery on a supercritical Galton–Watson (GW) tree. The model describes an epidemic in which infected vertices recover while the infection keeps spreading. The question is how fast, at least, the longest path and the largest cluster of currently infected vertices grow when the tree is infinite.

**Setting.** $G$ is a Galton–Watson tree rooted at $o$. Each vertex independently has a random number of children drawn from a fixed offspring law of mean $m$.

**Model.** On the tree $G=(V,E)$ with reference vertex $o$, put i.i.d. Exponential$(1)$ passage times $T_e$ on the edges and i.i.d. Exponential$(\gamma)$ recovery clocks $C_v$, $\gamma>0$, on the vertices. Vertex $v$ is *reached* at its first-passage time

$$\tau_v = \inf_{\pi: o \to v} \sum_{e \in \pi} T_e,$$

where the infimum runs over paths $\pi$ from $o$ to $v$. Vertex $v$ is *red* (infected) during $[\tau_v, \tau_v + C_v)$ and *black* (recovered) afterwards, and it never turns red again. Recovery changes colours but does not slow the spread. Let $H_t$ be the number of vertices of the longest (oriented) red path at time $t$. Let $M_t$ be the size (number of vertices) of the largest red cluster, a connected set of red vertices, at time $t$.

**Theorem.** If $G$ is a Galton–Watson tree with offspring mean $m \in (1,\infty)$, then for every $\gamma > 0$, almost surely on the event that $G$ is infinite,

$$\liminf_{t\to\infty}\frac{H_t\log t}{t} \ge m-1, \qquad \liminf_{t\to\infty}\frac{M_t\log\log t}{t} \ge m-1.$$

## Expansion

On a supercritical Galton–Watson tree, the reached set grows like $e^{(m-1)t}$ and there are exponentially many rays; a second-moment argument along the boundary finds rays whose last $\approx t/\log t$ vertices were all reached within a time window shorter than their recovery clocks.

## Sources

- Elisabetta Candellero and Tom Garcia-Sanchez, "First passage percolation with recovery", Stochastic Processes and their Applications 179 (2025), 104512, <https://doi.org/10.1016/j.spa.2024.104512>; numbering as in arXiv:2402.03930: Theorem 1.2.
