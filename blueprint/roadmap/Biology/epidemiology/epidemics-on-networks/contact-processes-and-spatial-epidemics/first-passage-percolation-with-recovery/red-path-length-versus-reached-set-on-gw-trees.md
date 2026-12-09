# Red path length versus reached set on GW trees

This page concerns first passage percolation with recovery on a supercritical Galton–Watson (GW) tree. The model describes an epidemic in which infected vertices recover while the infection keeps spreading. The question is how the longest path of currently infected vertices compares with the number of vertices the infection has reached so far.

**Setting.** $G$ is a Galton–Watson tree rooted at $o$. Each vertex independently has a random number of children drawn from a fixed offspring law of mean $m$.

**Model.** On the tree $G=(V,E)$ with reference vertex $o$, put i.i.d. Exponential$(1)$ passage times $T_e$ on the edges and i.i.d. Exponential$(\gamma)$ recovery clocks $C_v$, $\gamma>0$, on the vertices. Vertex $v$ is *reached* at its first-passage time

$$\tau_v = \inf_{\pi: o \to v} \sum_{e \in \pi} T_e,$$

where the infimum runs over paths $\pi$ from $o$ to $v$. Vertex $v$ is *red* (infected) during $[\tau_v, \tau_v + C_v)$ and *black* (recovered) afterwards, and it never turns red again. Recovery changes colours but does not slow the spread. Let $A_t = \{v : \tau_v \le t\}$ be the set of vertices reached by time $t$, and let $\#A_t$ be its number of vertices. Let $H_t$ be the number of vertices of the longest (oriented) red path at time $t$.

**Theorem.** If $G$ is a Galton–Watson tree with offspring mean $m \in (1,\infty)$, then for every $\gamma > 0$, almost surely on the event that $G$ is infinite, $\liminf_t H_t \log\log(\#A_t)/\log(\#A_t) \ge 1$.

## Expansion

On a supercritical Galton–Watson tree, the reached set grows like $e^{(m-1)t}$.

## Sources

- Elisabetta Candellero and Tom Garcia-Sanchez, "First passage percolation with recovery", Stochastic Processes and their Applications 179 (2025), 104512, <https://doi.org/10.1016/j.spa.2024.104512>; numbering as in arXiv:2402.03930: Corollary 1.3.
