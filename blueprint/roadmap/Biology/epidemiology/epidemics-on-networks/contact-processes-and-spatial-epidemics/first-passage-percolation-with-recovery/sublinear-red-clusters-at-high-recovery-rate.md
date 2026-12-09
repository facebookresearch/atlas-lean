# Sublinear red clusters at high recovery rate

This page concerns first passage percolation with recovery on a supercritical Galton–Watson tree of bounded degree. The model describes an epidemic in which infected vertices recover while the infection keeps spreading. The question is how the largest cluster of currently infected vertices grows when the recovery rate is large.

**Setting.** $G$ is a Galton–Watson tree rooted at $o$. Each vertex independently has a random number of children drawn from a fixed offspring law of mean $m$. The tree has bounded degree when that offspring law is bounded.

**Model.** On the tree $G=(V,E)$ with reference vertex $o$, put i.i.d. Exponential$(1)$ passage times $T_e$ on the edges and i.i.d. Exponential$(\gamma)$ recovery clocks $C_v$, $\gamma>0$, on the vertices. Vertex $v$ is *reached* at its first-passage time

$$\tau_v = \inf_{\pi: o \to v} \sum_{e \in \pi} T_e,$$

where the infimum runs over paths $\pi$ from $o$ to $v$. Vertex $v$ is *red* (infected) during $[\tau_v, \tau_v + C_v)$ and *black* (recovered) afterwards, and it never turns red again. Recovery changes colours but does not slow the spread. Let $M_t$ be the size (number of vertices) of the largest red cluster, a connected set of red vertices, at time $t$.

**Proposition.** If $G$ is a Galton–Watson tree with offspring mean $m \in (1,\infty)$ that has bounded degree (its offspring law is bounded), then for every $\varepsilon > 0$ there is $\gamma_c > 0$ such that for all $\gamma > \gamma_c$, almost surely $\limsup_t M_t/t \le \varepsilon$.

## Sources

- Elisabetta Candellero and Tom Garcia-Sanchez, "First passage percolation with recovery", Stochastic Processes and their Applications 179 (2025), 104512, <https://doi.org/10.1016/j.spa.2024.104512>; numbering as in arXiv:2402.03930: Proposition 1.4 (its last statement).
