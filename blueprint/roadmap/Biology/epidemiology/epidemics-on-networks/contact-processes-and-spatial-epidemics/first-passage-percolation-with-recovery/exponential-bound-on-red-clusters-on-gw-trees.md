# Exponential bound on red clusters on GW trees

This page concerns first passage percolation with recovery on a supercritical Galton–Watson (GW) tree, a model of an epidemic in which infected vertices recover while the infection keeps spreading. It asks how fast, at most, the largest cluster of currently infected vertices can grow.

**Setting.** $G$ is a Galton–Watson tree rooted at $o$. Each vertex independently has a random number of children drawn from a fixed offspring law of mean $m$.

**Model.** On the tree $G=(V,E)$ with reference vertex $o$, put i.i.d. Exponential$(1)$ passage times $T_e$ on the edges and i.i.d. Exponential$(\gamma)$ recovery clocks $C_v$, $\gamma>0$, on the vertices. Vertex $v$ is *reached* at its first-passage time

$$\tau_v = \inf_{\pi: o \to v} \sum_{e \in \pi} T_e,$$

where the infimum runs over paths $\pi$ from $o$ to $v$. Vertex $v$ is *red* (infected) during $[\tau_v, \tau_v + C_v)$ and *black* (recovered) afterwards, and it never turns red again. Recovery changes colours but does not slow the spread. Let $M_t$ be the size (number of vertices) of the largest red cluster, a connected set of red vertices, at time $t$.

**Proposition.** If $G$ is a Galton–Watson tree with offspring mean $m \in (1,\infty)$, then for every $\gamma > 0$, almost surely $M_t e^{-(m-1+\delta)t} \to 0$ for every $\delta > 0$.

## Expansion

The upper bound compares $M_t$ with the size of the reached set.

## Sources

- Elisabetta Candellero and Tom Garcia-Sanchez, "First passage percolation with recovery", Stochastic Processes and their Applications 179 (2025), 104512, <https://doi.org/10.1016/j.spa.2024.104512>; numbering as in arXiv:2402.03930: Proposition 1.4 (its first statement).
