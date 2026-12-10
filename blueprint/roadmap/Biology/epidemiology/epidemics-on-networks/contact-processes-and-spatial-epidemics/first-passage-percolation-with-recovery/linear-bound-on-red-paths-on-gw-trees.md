# Linear bound on red paths on GW trees

This page concerns first passage percolation with recovery on a supercritical Galton–Watson (GW) tree, a model of an epidemic in which infected vertices recover while the infection keeps spreading. It asks how fast, at most, the longest path of currently infected vertices can grow.

**Setting.** $G$ is a Galton–Watson tree rooted at $o$. Each vertex independently has a random number of children drawn from a fixed offspring law of mean $m$.

**Model.** On the tree $G=(V,E)$ with reference vertex $o$, put i.i.d. Exponential$(1)$ passage times $T_e$ on the edges and i.i.d. Exponential$(\gamma)$ recovery clocks $C_v$, $\gamma>0$, on the vertices. Vertex $v$ is *reached* at its first-passage time

$$\tau_v = \inf_{\pi: o \to v} \sum_{e \in \pi} T_e,$$

where the infimum runs over paths $\pi$ from $o$ to $v$. Vertex $v$ is *red* (infected) during $[\tau_v, \tau_v + C_v)$ and *black* (recovered) afterwards, and it never turns red again. Recovery changes colours but does not slow the spread. Let $H_t$ be the number of vertices of the longest (oriented) red path at time $t$.

**Proposition.** If $G$ is a Galton–Watson tree with offspring mean $m \in (1,\infty)$, then for every $\gamma > 0$, almost surely $\limsup_t H_t/t \le \bar c$ for a constant $\bar c > 1$.

## Expansion

The upper bound compares $H_t$ with the height of first passage percolation.

## Sources

- Elisabetta Candellero and Tom Garcia-Sanchez, "First passage percolation with recovery", Stochastic Processes and their Applications 179 (2025), 104512, <https://doi.org/10.1016/j.spa.2024.104512>; numbering as in arXiv:2402.03930: Proposition 1.4 (its second statement).
